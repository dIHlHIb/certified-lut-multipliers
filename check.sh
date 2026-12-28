#!/bin/sh
# Recheck from sources alone with the installed Lean and its standard library.
set -eu
cd "$(dirname "$0")"
exec python3 -B - "$@" <<'PY'
import os, re, runpy, shutil, subprocess, tempfile, sys
from pathlib import Path

if sys.argv[1:] not in ([], ["--sat"]):
    raise SystemExit("Usage: sh check.sh [--sat]")
include_sat = len(sys.argv) > 1
sys.argv = ["translate.py"]
runpy.run_path("translate.py",run_name="__main__")
lean = shutil.which(os.environ.get("LEAN","lean"))
if not lean:
    raise SystemExit("Set LEAN to the executable for Lean 4.19.0.")
lean = os.path.abspath(lean)
env = dict(os.environ, LEAN_PATH=".", LEAN_NUM_THREADS="1",
           ELAN_TOOLCHAIN=os.environ.get("ELAN_TOOLCHAIN", "leanprover/lean4:v4.19.0"))
version = subprocess.check_output([lean,"--version"],text=True,env=env)
if "version 4.19.0," not in version:
    raise SystemExit("Expected Lean 4.19.0")
print(version.strip(),flush=True)
expected = Path("AXIOMS.txt").read_text().splitlines()
forbidden = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|partial|"
                       r"notation|infix[lr]?|prefix|postfix|syntax|macro|macro_rules|elab|"
                       r"elab_rules|run_cmd|run_tac|ofReduceBool)\b")
report = []
work = tempfile.mkdtemp()
try:
    base = [Path("lean") / (name + ".lean") for name in ("Products", "Tiles", "Wide")]
    models = [Path("lean") / (name + ".lean") for name in
              ("Model", "Optimal", "Claims", "PinProof", "Trace", "Demands", "Audit")]
    models += sorted(Path("lean").glob("Proof_*.lean"))
    models.append(Path("lean/Core.lean"))
    if set(base + models) != set(Path("lean").glob("*.lean")):
        raise SystemExit("Unexpected Lean file list")
    for file in base + models:
        source = file.read_text()
        match = forbidden.search(source)
        if match:
            raise SystemExit(f"{file} contains {match[0]}")
        if not include_sat and file in base:
            source, n = re.subn(r"(?m)^example [^\n]+\n  unfold [^\n]+\n  bv_decide\n", "", source)
            if n != source.count("\ntheorem ") or "bv_decide" in source:
                raise SystemExit("Unexpected SAT example layout")
        (Path(work)/file.name).write_text(source)
        print("Checking", file, flush=True)
        result = subprocess.run([lean,"-j1","-DwarningAsError=true","-o",file.stem+".olean",file.name],
                                cwd=work,env=env,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,text=True)
        print(result.stdout,end="",flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        report.extend(line for line in result.stdout.splitlines() if "axioms" in line)
finally:
    for artifact in Path(work).iterdir():
        if artifact.is_file():
            artifact.unlink()
    Path(work).rmdir()
if not report or report != expected:
    raise SystemExit("Unexpected axiom report")
print("Lean checks passed.")
PY

