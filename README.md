# Exact small multiplier tiles on dual-output FPGA LUTs

Use these Verilog circuits to multiply small numbers on AMD/Xilinx 7-series FPGAs. Some compute a whole product. Each of the 29 tiles computes a fixed part of a larger product. For the tiles and the 3×3 and 4×2 multipliers, you can compare your design’s lookup table (LUT) count with [a proven minimum](paper.pdf).

[Böttcher and Kumm, ARITH 2024, Table II](https://www.ac.uma.es/arith2024/papers/Small%20Logic-Based%20Multipliers%20with%20Incomplete%20Sub-Multipliers%20for%20FPGAs.pdf) report five LUTs for unsigned 3×3 and 4×2. The later [Virtex table](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/mult/summary.txt) associated with [Fiege et al.](https://doi.org/10.1145/3873112) already lists four elements for both. It also lists four for each of the 29 **incomplete** tiles studied here.

**Each selected tile needs exactly three LUT sites with general acyclic routing and no dedicated carry.** At that cost 28 need two levels. Row 15624 needs three. The published Virtex sweep uses different wiring and carry rules, so its four-element entries cannot establish a saving under those rules. Against the best of four packed Yosys and ABC maps under the same LUT-only rules, the explicit circuits use one fewer site on 25 selected masks and tie on four. These masks were selected for successful constructions. They do not estimate typical savings.

## Use the Verilog

Use [extra.v](extra.v) for the masks and wider products, or [products.v](products.v) for 3×3 and 4×2. Compile with the target's LUT6 and LUT6_2 primitives. For simulation supply compatible primitive models. Ports are raw binary words with bit zero least significant. In product names the two letters specify x and y respectively, with `u` for unsigned and `s` for two's complement. The choice is fixed at design time.

```verilog
wire [5:0] part;
wire [6:0] complete;
tile_21860 partial_sum (.x(x[3:0]), .y(y[2:0]), .p(part));
mul43_uu full_product (.x(x[3:0]), .y(y[2:0]), .p(complete));
```

The second module returns x times y. The first returns the full selected sum. Each row of [tiles.tsv](tiles.tsv) identifies a mask with three groups of four characters. Group j belongs to y[j]. Character i selects x[i], with indices increasing **from left to right**. A selected pair contributes 2^(i+j) times x[i] times y[j]. Thus `1110/1111/0010` gives `(x & 7)*y[0] + 2*x*y[1] + 4*(x & 4)*y[2]` in integer arithmetic. A complete multiplier must also cover the omitted terms.

| Function | Sites | LUT levels | What is proved |
|---|---:|---:|---|
| 28 selected tiles | 3 | 2 | Minimum sites, then minimum depth |
| `tile_15624` | 3 | 3 | Minimum sites, then minimum depth |
| `mul33_*`, `mul42_*` | 4 | 2 | Minimum sites in all eight sign cases |
| `direct33_*`, `direct42_*` except below | 5 | 1 | Minimum for one level |
| `direct42_su` | 4 | 1 | Minimum sites |
| `mul43_uu` | 7 | 4 | Upper bound |
| `mul53_uu` | 10 | 6 | Upper bound |
| `mul63_uu` | 13 | 8 | Upper bound |
| `mul44_ss` | 11 | 6 | Upper bound |

## Reproduce offline

From this directory run the following command with a POSIX shell, Python 3.10+ with assertions enabled, Yosys including the Xilinx libraries, and `yosys-abc` on PATH. No Python packages, network access or proprietary tools are required. The reported synthesis checks used Yosys 0.72+post (ce77108c5) and Berkeley ABC 1.01 (build dated 15 December 2026). Mapping results can vary by version.

```sh
./reproduce.sh
```

* [check.py](check.py) parses the supplied Verilog subset directly. It checks the module list, widths, drivers, pin connections, sites, depth and every output on 5,888 module-input combinations. It compares INIT address classes to integer arithmetic, verifies six distinct output demands where required and rejects mutations of I5 and INIT.
* [bounds.py](bounds.py) enumerates attainable sets of output bits after each site, including the live-selector case of LUT6_2. It proves the unrestricted three-site exclusions even granting free wire inversions. The one-level matching test uses ordinary wires. At one level 26 tiles require four sites. Rows 15576, 15610 and 15624 have outputs depending on seven inputs.
* [generate.py](generate.py) searches for a shared bit by graph coloring. [extras.py](extras.py) searches for output pairs and adds wider conditional rows. Both Verilog files must regenerate byte for byte.
* [harness.py](harness.py) checks the primitives before and after the xc7 synthesis steps. Once only explicit sites remain it skips generic mapping. Yosys reloads the written netlists with Xilinx models and proves all 49 equivalent to [spec.v](spec.v) by SAT. A changed INIT must yield a counterexample. [mapped.py](mapped.py) also follows every wire of the mapped JSON one input row at a time, checks that all dual I5 pins are high and recounts the sites and levels.
* [baseline.py](baseline.py) starts separately from arithmetic RTL, including plain `x * y` for unsigned products. It checks every ABC output on every row and prints node counts and packed site counts. This empirical control is independent of the lower bounds.

## What the comparisons mean

**Local synthesis.** Yosys runs `synth -noabc` and exports one BLIF per function. Separate ABC runs use the single-cost LUT optimization sequence with a six-input library. The four variants use `if`, `if -a`, `if -K 5` and `if -K 5 -a`. The last two set the cut size during mapping. For each resulting network we minimize sites over acyclic pairings of the fixed single-output functions, preserving their local truth tables. This extra packing step is our code. It does not perform resynthesis or exploit unreachable local inputs.

| Full unsigned product | ARITH 2024 | Best packed ABC map | Explicit sites |
|---|---:|---:|---:|
| 3×3 | 5 | 5 | 4 |
| 4×2 | 5 | 4 | 4 |
| 4×3 | 9 | 8 | 7 |
| 5×3 | 12 | 10 | 10 |
| 6×3 | 14 | 13 | 13 |

The four mask ties are **16795, 16798, 20342 and 21271**. The best packed map uses four sites for every other selected mask. The older ARITH counts come from Vivado 2022.1 on Kintex-7 and include combining partial results. [Langhammer and Baeckler, ARITH 2018, Table II and §IV](https://www.ecs.umass.edu/arith-2018/pdf/arith25_13.pdf) report 6, 7 and 8 for the three wider dimensions using Intel logic modules with two arithmetic bits. Those units differ from this model.

**Public tile data.** The [mask generator](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/mult/generate_mult_descriptions.py) and [evaluation script](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/mult/eval.py) define the masks and the minimum recorded successful basic logic element (BLE) budget. Compression overhead enters a separate efficiency statistic. One Virtex BLE models a LUT position plus associated resources. The [sweep](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/mult/run_local.py) enables a transparent-latch option and allows dedicated carry propagation. It omits `-u`, the [option](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/user_interface.py) for routing prior LUT outputs to later LUT inputs in the [Virtex model](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/virtexSolver.py). Our tiles use this routing and no carry primitive. A difference of one in these counts establishes no improvement within that restricted sweep.

The offline command uses the selected facts in `tiles.tsv`. To verify the external rows as well, save the unmodified [raw summary at f01560252512](https://gitlab.uni-kassel.de/uk025743/fpga-logic-model/-/raw/f015602525123079f74e1f74733c2a990126b406/mult/summary.txt) locally and pass its path to `./reproduce.sh`. The checker verifies SHA-256, both orientations, line numbers, costs and slack, plus the three smaller unsigned full-product entries.

**Other comparators.** FloPoCo's [Gen7 catalogue at b3d4118ebeb1](https://gitlab.com/flopoco/flopoco/-/raw/b3d4118ebeb161b33246f8f9e3af2af3ba884bd5/code/VHDLOperators/include/flopoco/IntMult/BaseMultiplierLUTMappingXilinxUltraScale.hpp) includes a four-LUT 3×3 with carry. We found none of the 29 masks in either orientation in that array. This checks the catalogue alone. For signed 4×4, [Fellouh et al.](https://ieeexplore.ieee.org/abstract/document/11673975) report 12 LUTs and two carry blocks. The [FloPoCo Booth cost formula](https://gitlab.com/flopoco/flopoco/-/raw/b3d4118ebeb161b33246f8f9e3af2af3ba884bd5/code/VHDLOperators/src/IntMult/BaseMultiplierBoothArrayXilinx.cpp) estimates ten for that case. We include the eleven-site circuit only as a carry-free example.

## Limits

One [LUT6_2](https://docs.amd.com/r/en-US/ug953-vivado-7series-libraries/LUT6_2) occupies one [7-series LUT position](https://docs.amd.com/r/en-US/ug474_7Series_CLB/Look-Up-Table). Every supplied dual-output instance ties I5 high, so both functions share I0 through I4 and read separate INIT halves. The proofs also permit a variable I5, with both outputs reading the same lower half when I5 is low. A site can use only primary inputs, constants and outputs of earlier sites. Neither output can feed an input of its own site. Constants, routing and fanout are free. No dedicated carry, hard mux, DSP, register or memory is counted or used in these circuits.

The checks establish primitive semantics and logical resource counts. We did not run Vivado, Quartus or FloPoCo, place or route a device, or measure timing, power or slice area. Wider examples have no matching lower bound here. No worldwide priority claim is made.

## Authorship and review

GitHub user dIHlHIb. Proofs, programs and text were produced with heavy use of AI systems. For the original version, two independent AI reviews re-derived the site bounds and tested the pairing rules. The first checked every circuit and added the tile depth classification and the ABC comparison. The earlier site-count proofs and documentation were AI-assisted. An independent AI reader compared the earlier Lean statements with the text. No human expert or journal has reviewed this work.

[MIT for code and CC BY 4.0 for original text](LICENSE) · [Citation metadata](CITATION.cff) · [Paper source](paper.tex)

## Lean proof of the exact costs

Lean proves the 49 translated BitVec circuits correct on all inputs. These cover the 29 selected sums, sixteen 3×3 and 4×2 multipliers and four wider products. Python checks the correspondence to the supplied Verilog. HDL and physical device semantics are outside the proof.

[The statement](lean/Claims.lean) and [the theorem](lean/Core.lean) cover the first five rows of the cost table. In the acyclic LUT model, each of the **29 selected tiles** requires exactly three sites. At three sites the minimum depth is two for 28 masks and three for row 15624. Every 3×3 and 4×2 product needs exactly four sites across all sign choices. At one level the minimum is five except for signed x times unsigned y at 4×2, which needs four.

Lean checks explicit site lists, the depths of their six output ports and all input rows. It also verifies the [separating row certificates](certificates.py) against arbitrary acyclic circuits, including variable sixth pins. The certificate generator is outside the trusted proof. The stronger free-inversion experiment, the exact one-level classification for tiles, the resource counts for wider products, synthesis comparisons and external tables remain outside this theorem.

Author dIHlHIb. The proof additions and text are AI-made and have had no human review.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. See [STATUS.md](STATUS.md) for the statement comparison, [the build guide](lean/README.md) for the site model and [AXIOMS.txt](AXIOMS.txt) for the dependencies.
