"""Regenerate or compare the Lean netlists, using only the published HDL and mask table."""
import csv, re, sys
from pathlib import Path
root=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else root
assert __debug__
masks={'tile_'+r['line']:r['rows'] for r in csv.DictReader((src/'tiles.tsv').read_text().splitlines(),delimiter='\t')}
pre="""import Std.Tactic.BVDecide

namespace Products
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
-- I0 is the least significant address bit. O5 forces I5 to zero.
def lut (init : BitVec 64) (i0 i1 i2 i3 i4 i5 : BitVec 1) : BitVec 1 :=
  (init >>> (i5 ++ i4 ++ i3 ++ i2 ++ i1 ++ i0)).extractLsb' 0 1

-- The full sum fits in 8 bits even with no omitted terms (15 * 7).
def selected (a b c x : BitVec 4) (y : BitVec 3) : BitVec 8 :=
  (x &&& a).zeroExtend 8 * (y.extractLsb' 0 1).zeroExtend 8 +
  (x &&& b).zeroExtend 8 * (y.extractLsb' 1 1).zeroExtend 8 * 2 +
  (x &&& c).zeroExtend 8 * (y.extractLsb' 2 1).zeroExtend 8 * 4

"""
def circuit(part):
    header,*ops,empty=map(str.strip,part.split(';'))
    name,x,y,p=re.fullmatch(r'module (\w+)\(input \[(\d+):0\] x, input \[(\d+):0\] y, output \[(\d+):0\] p\)',header).groups()
    a,b,w=[int(k)+1 for k in [x,y,p]]
    assert not empty
    args=f'(x : BitVec {a}) (y : BitVec {b})'
    out=f'def {name} {args} : BitVec {w} :=\n'
    width=dict(x=a,y=b,p=w)
    def ports(label):
        if label in ("1'b0","1'b1"): return [label]
        key,hi,lo=re.fullmatch(r'(\w+)(?:\[(\d+)(?::(\d+))?\])?',label).groups()
        n=width[key]
        if n==0:
            assert hi is None
            return [key]
        hi,lo=(int(hi),int(lo or hi)) if hi else (n-1,0)
        assert 0<=lo<=hi<n
        return [f'{key}_{i}' for i in range(lo,hi+1)]
    wires={"1'b0":'0',"1'b1":'1'}
    for q in ['x','y']:
        for i,u in enumerate(ports(q)): wires[u]=f"({q}.extractLsb' {i} 1)"
    def drive(u,expr):
        nonlocal out
        assert u not in wires
        wires[u]=u
        out+=f'  let {u} : BitVec 1 := {expr}\n'
    for op in ops:
        if op.startswith('wire '):
            size,k=re.fullmatch(r'wire (?:\[(\d+):0\] )?(\w+)',op).groups()
            assert k not in width
            width[k]=int(size)+1 if size else 0
        elif op.startswith('assign '):
            dst,rhs=op[7:].split(' = ')
            for d,s in zip(ports(dst),ports(rhs),strict=True): drive(d,wires[s])
        else:
            dual,init,instance,links=re.fullmatch(r"LUT6(_2)? #\(\.INIT\(64'h([0-9A-F]{16})\)\) (\w+) \((.*)\)",op,re.S).groups()
            pins={}
            for link in links.split(','):
                pad,k=re.fullmatch(r'\.(\w+)\(([^()]+)\)',link.strip()).groups()
                assert pad not in pins
                pins[pad],=ports(k)
            ins=[wires[pins.pop(f'I{i}')] for i in range(6)]
            assert set(pins)==({'O5','O6'} if dual else {'O'})
            out+=f'  -- {instance}\n'
            for pad,u in pins.items():
                drive(u,'lut 0x'+init+' '+' '.join(ins[:5]+['0'] if pad=='O5' else ins))
    out+='  '+' ++ '.join(wires[u] for u in reversed(ports('p')))+'\n\n'
    defs=name+' lut'
    if name in masks:
        assert (a,b,w)==(4,3,6)
        rows=masks[name]
        bits=' '.join('0b'+r[::-1] for r in rows.split('/'))
        out+='-- '+rows+' in tiles.tsv, low x bit first in each row\n'
        goal=f'({name} x y).zeroExtend 8 = selected {bits} x y'
        defs+=' selected'
    else:
        sx,sy=name[-2:]
        assert w==a+b and name.endswith(f'{a}{b}_{sx}{sy}') and {sx,sy}<={'s','u'}
        ext=lambda v,s:f'({v}.'+('signExtend' if s=='s' else 'zeroExtend')+f' {w})'
        goal=f"{name} x y = {ext('x',sx)} * {ext('y',sy)}"
    out+=f'''-- Separate SAT replay. The named theorem below is entirely kernel checked.
example {args} : {goal} := by
  unfold {defs}
  bv_decide

theorem {name}_correct : ∀ {args}, {goal} := by
  decide +kernel
#print axioms {name}_correct

'''
    return name,out
groups={}
for f in ['extra.v','products.v']:
    *parts,end=re.sub('//[^\n]*','',(src/f).read_text()).split('endmodule')
    assert not end.strip()
    for part in parts:
        name,s=circuit(part)
        assert name not in groups
        groups[name]=s
assert len(masks)==29 and len(groups)==49 and masks.keys()<=groups.keys()
for label,keys in [('Tiles',list(masks)),('Products',[k for k in groups if k not in masks and ('33_' in k or '42_' in k)]),('Wide',[k for k in groups if k not in masks and '33_' not in k and '42_' not in k])]:
    text=pre+''.join(groups[k] for k in keys)+'end Products\n'
    f=root/'lean'/(label+'.lean')
    if '--write' in sys.argv: f.write_text(text)
    else: assert f.read_text()==text, f
    print(label,len(keys))
