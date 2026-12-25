"""Make a hierarchy-preserving synthesis harness and formal checks."""
from pathlib import Path
from sys import argv
out = Path(argv[1])
tops = {}
for shape in ['33','42','43','53','63','44']:
    nx,ny = map(int,shape)
    for mode in ['uu','us','su','ss']:
        if nx+ny>6 and mode!=('ss' if ny==4 else 'uu'):
            continue
        for kind in (['mul','direct'] if nx+ny==6 else ['mul']):
            name = kind + shape + '_' + mode
            sites = 4 if kind=='mul' or name=='direct42_su' else 5
            depth = 2 if kind=='mul' else 1
            if nx+ny>6:
                sites,depth = {'43':(7,4),'53':(10,6),'63':(13,8),'44':(11,6)}[shape]
            params = f'-set NX {nx} -set NY {ny} -set SX {int(mode[0]=="s")} -set SY {int(mode[1]=="s")}'
            tops[name] = nx,ny,nx+ny,sites,depth,'spec',params
for line in Path('tiles.tsv').read_text().splitlines()[1:]:
    num,rows,_,cost = line.split()
    mask = int(rows.replace('/','')[::-1],2)
    tops['tile_'+num] = 4,3,6,3,3 if num == '15624' else 2,'masked',f'-set M {mask}'
assert len(tops)==49
size = sum(v[2] for v in tops.values())
with (out/'all.v').open('w') as f:
    print(f'module suite(input [8:0] xy, output [{size-1}:0] p);', file=f)
    pos = 0
    for name,(nx,ny,np,*_) in tops.items():
        print(f'{name} u{pos}(xy[{nx-1}:0], xy[{nx+ny-1}:{nx}], p[{pos+np-1}:{pos}]);',file=f)
        pos += np
    print('endmodule',file=f)

def counts():
    for name,(_,_,_,sites,*_) in tops.items():
        kinds = ' '.join(name+'/t:LUT'+k for k in ('3','4','5','6','6_2'))
        yield f'select -assert-count {sites} {kinds}'
        yield f'select -assert-count {sites} {name}/c:*'

synth = 'synth_xilinx -family xc7 -top suite -noiopad -noclkbuf -nodsp'
ys = [f'read_verilog products.v extra.v {out}/all.v', synth+' -run :map_luts',
      *counts(), 'opt_expr -mux_undef -noclkinv', 'clean',
      'opt_lut_ins -tech xilinx', synth+' -run finalize:', *counts()]
ys += ['ltp -noff '+name for name in tops]
ys += [f'write_json {out}/mapped.json', f'write_verilog -noattr {out}/mapped.v',
       'design -reset','read_verilog +/xilinx/cells_sim.v',
       f'read_verilog {out}/mapped.v spec.v','design -save reload']
for name,(_,_,_,_,_,spec,params) in tops.items():
    ys += ['design -load reload', f'chparam {params} {spec}',
           f'miter -equiv -make_outputs {spec} {name} verify','prep -top verify -flatten',
           'sat -verify -prove trigger 0 -show-inputs -show-outputs']
(out/'run.ys').write_text('\n'.join(ys)+'\n')

if len(argv) > 2:
    log = (out/'log').read_text()
    assert log.count('SAT proof finished - no model found: SUCCESS!') == len(tops)
    for name,(_,_,_,sites,depth,*_) in tops.items():
        if depth:
            assert f'Longest topological path in {name} (length={depth})' in log, name
    print("49 xc7 netlists passed cell counts, depths and SAT equivalence")
    net = (out/'mapped.v').read_text()
    old = "64'h8000a08060c0ca60"
    assert old in net
    (out/'bad.v').write_text(net.replace(old,"64'h8000a08060c0ca61"))
    (out/'bad.ys').write_text(f"""read_verilog +/xilinx/cells_sim.v
read_verilog {out}/bad.v spec.v
chparam -set M 1271 masked
miter -equiv -make_outputs masked tile_21860 verify
prep -top verify -flatten
sat -falsify -prove trigger 0 -show-inputs -show-outputs
""")
