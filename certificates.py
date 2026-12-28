"""Generate Lean proof data. Author dIHlHIb. AI-made, no human review.
The search is untrusted. Lean checks the rows, the branches and the bounds.
Run from the repository root with python3 -B certificates.py.
"""
from itertools import combinations
from pathlib import Path
import re
from check import specs, columns
from bounds import edges


def row(r):
    return f'({r % (1<<a)},{r >> a})'


def ls(items):
    return '[' + ','.join(map(str,items)) + ']'


def diff(u, v):
    return [r for r in range(nrows) if (u ^ v) >> r & 1]


def cover(needs):
    ans = []
    while needs:
        r = max(range(nrows), key=lambda r: sum((w >> r) & 1 for w in needs))
        ans.append(r)
        needs = {w for w in needs if not (w >> r) & 1}
    return ans


def separate():
    return ls(map(row, cover({i ^ j for i,j in combinations([0,full]+x+p,2)})))


def cut(done,i,j):
    # Ignore the unused product pin, which is zero on all probes.
    avail = x + [p[k] for k in done]
    u,v=p[i],p[j]
    needs = {(u ^ v) & ~w for w in avail+[0]}
    low = cover(needs-{0})
    tests = {}
    for s in [full]+[w for w in avail+[0] if not (u ^ v) & ~w]:
        masks = {}
        for r in range(nrows):
            for t in range(r):
                if ((u >> r ^ u >> t) & 1 or
                    (not (s >> r ^ s >> t) & 1 and (v >> r ^ v >> t) & 1)):
                    k = addr[r] ^ addr[t]
                    masks.setdefault(k,(r,t))
        # Only inclusion-minimal sets of distinguishing pins are needed.
        pins = (1<<len(x))-1 + sum(1<<(len(x)+k) for k in done)
        minimal = {}
        for k in sorted(masks,key=lambda k:(k&pins).bit_count()):
            if not any(h & k == h for h in minimal):
                minimal[k & pins]=masks[k]
        def prove(used):
            for k,pr in minimal.items():
                if k & used: continue
                tests[pr]=k.bit_count()
                if used.bit_count()==5: return
                for b in range(len(x)+6):
                    if k>>b & 1: prove(used | 1<<b)
                return
            raise ValueError((name,done,i,j,used))
        prove(0)
    qs=ls(f'({row(r)},{row(t)})' for r,t in sorted(tests,key=tests.get))
    return '⟨'+ls(map(row,low))+','+qs+'⟩'


def table(fn, data,ty='Cut',default='⟨[],[]⟩'):
    args='List Nat → ' if ty!='Cut' else ''
    print(f'private def {fn} : {args}Nat → Nat → {ty}',file=o)
    for key,value in data.items():
        print(f'  | {",".join(map(str,key))} => {value}',file=o)
    print(f'  | {"_, " if args else ""}_, _ => {default}\n',file=o)


def book():
    data,shallow={},{}
    def go(xs):
        done = sorted((set(range(6))-set(xs)) & set(allow))
        pairs = edges(x+[p[k] for k in done],p,xs,False)
        for i in xs:
            for j in xs:
                if i==j: continue
                if {i,j} in pairs:
                    if i not in allow: shallow[i,i] = cut([],i,i)
                    if j not in allow: shallow[i,j] = cut([],i,j)
                    if i<j: go([k for k in xs if k not in (i,j)])
                else:
                    key=(ls(xs),i,j)
                    if key not in data: data[key]='some '+cut(done,i,j)
    go(list(range(6)))
    table('cuts',data,'Option Cut','none')
    table('guardCuts',shallow)
    print(f'private def ledger : Book := ⟨{ls(allow)},cuts,guardCuts⟩',file=o)
    print('private theorem tight : audit target ledger 3 inputs bits = true := by\n  decide +kernel\n',file=o)


def direct():
    es=edges(x,p,range(6),False)
    light=set().union(*es)
    wt=[1 if i in light else 2 for i in range(6)]
    assert (sum(wt)+1)//2 == one
    print(f'private def weight (i : Nat) := if i ∈ {ls(sorted(light))} then 1 else 2\n',file=o)
    table('primary',{(i,j):cut([],i,j) for i in range(6) for j in range(6)
                     if i!=j and wt[i]+wt[j]>2})
    print('private theorem flat : directCheck target weight primary = true := by\n  decide +kernel\n',file=o)


def witness(key):
    # Port numbers in the site model. A single-output LUT uses O6.
    src=Path('products.v').read_text().split('module '+key+'(')[1].split('endmodule')[0]
    wires={"1'b0":0,"1'b1":1}
    wires.update({f'x[{i}]':2+i for i in range(a)})
    wires.update({f'y[{i}]':6+i for i in range(b)})
    sites=[]
    for init,links in re.findall(r"LUT6(?:_2)? #\(\.INIT\(64'h(\w+)\)\) \w+ \((.*?)\);",src,re.S):
        ports=dict(re.findall(r'\.(\w+)\(([^)]+)\)',links))
        pins=[wires[ports[f'I{i}']] for i in range(6)]
        for pad in ['O5','O6','O']:
            if pad in ports: wires[ports[pad]]=9+2*len(sites)+(pad!='O5')
        sites.append('⟨0x'+init+', '+', '.join(map(str,pins))+'⟩')
    print('  · refine ⟨['+',\n             '.join(reversed(sites))+'],',file=o)
    print('      ⟨'+', '.join(str(wires[f'p[{i}]']) for i in range(6))+'⟩, ?_, rfl, rfl⟩',file=o)
    print('    unfold Realizes\n    decide +kernel',file=o)


def emit():
    print('import Audit\nimport Optimal\n\n/-! Author dIHlHIb. AI-made, no human review. Generated by certificates.py. -/',file=o)
    print('namespace Products.Sites.'+name+'\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n',file=o)
    print(f'private def target : Word := {target}',file=o)
    print('private theorem distinctBits : sep target '+separate()+' = true := by\n  decide +kernel\n',file=o)
    if tile: claim='TileOptimum '+args+' '+str(d)
    else: claim=f'ProductOptimum ({target}) {one}'
    if not tile or d==3: book()
    if not tile or d==2: direct()
    print('theorem optimum : '+claim+' := by',file=o)
    if tile:
        print(f'  refine ⟨{name}_minimum, ?_⟩\n  intro ss p ok price\n  apply Nat.le_of_not_lt\n  intro lt',file=o)
        if d==3:
            print('  have h := exclusion distinctBits tight (Or.inl (Nat.le_refl 2)) (ss := ss) (p := p) ok (by omega)',file=o)
        else:
            print('  have h := oneLayer (k := 4) distinctBits flat (by decide) ss p ok (by omega)',file=o)
        print('  omega',file=o)
    else:
        print('  refine ⟨?_, ?_, ?_, oneLayer distinctBits flat (by decide)⟩',file=o)
        witness(name)
        print('  · intro ss p ok\n    exact exclusion distinctBits tight (Or.inr (List.Subset.refl _)) ok (Nat.le_refl _)',file=o)
        witness(name.replace('mul','direct'))
    print('#print axioms optimum\nend Products.Sites.'+name,file=o)


names=[]
for name,(a,b,w,spec,_,d) in specs():
    if w!=6 or name.startswith('direct'): continue
    tile=name.startswith('tile')
    if tile:
        args=' '.join(f'0b{i:04b}' for i in spec)
        target='selected '+args
    else:
        target=f'product{a}{b} '+' '.join(str(ch=='s').lower() for ch in spec)
    one=4 if tile or name=='mul42_su' else 5
    allow=list(range(3 if d==3 else 6))
    x,p=columns(a,b,w,spec)
    nrows=1<<(a+b)
    full=(1<<nrows)-1
    addr=[sum((u>>i&1)<<j for j,u in enumerate(x+p)) for i in range(nrows)]
    names.append(name)
    with open('lean/Proof_'+name+'.lean','w') as o: emit()

with open('lean/Core.lean','w') as o:
    for name in names: print('import Proof_'+name,file=o)
    print('''
/-! Author dIHlHIb. AI-made, no human review. -/
namespace Products.Sites
theorem selected_optima : SelectedTiles := by
  exact ⟨'''+',\n    '.join(k+'.optimum' for k in names if k.startswith('tile'))+'⟩',file=o)
    print('''
theorem full_optima : FullProducts := by
  intro sx sy
  cases sx <;> cases sy
  · exact ⟨mul33_uu.optimum,mul42_uu.optimum⟩
  · exact ⟨mul33_us.optimum,mul42_us.optimum⟩
  · exact ⟨mul33_su.optimum,mul42_su.optimum⟩
  · exact ⟨mul33_ss.optimum,mul42_ss.optimum⟩

theorem core_optima : Core := ⟨selected_optima,full_optima⟩
#print axioms core_optima
end Products.Sites''',file=o)
