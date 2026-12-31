import json,subprocess,collections,os
D='/tmp/f12/fpga/vc707-netlist/'; base=open('mini.fasm').read().split('\n'); L=json.load(open('cls.json')); adj={(m['old'],m['new']):m for m in json.load(open('ds/adj.json'))}
for m in L:
    k=(m['old'],m['new']); m['sim']=adj.get(k,{}).get('sim'); m['reach']=adj.get(k,{}).get('reach')
    f=base[:]; f[m['line']]=m['new']; open('s.fasm','w').write('\n'.join(f)); a=['mini.json','mini','mini_pl.json','s.fasm']
    m['settings']=subprocess.run(['python3',D+'settings.py']+a,capture_output=True).returncode!=0; m['lutram']=subprocess.run(['python3',D+'lutram.py']+a,capture_output=True).returncode!=0
C=collections.Counter()
for m in L:
    r='pads' if False else ('same bits' if m['null'] else 'LVS' if m['caught'] else 'new checks' if m['settings'] or m['lutram'] else 'open'); m['by']=r; C[(m['class'],r)]+=1
for k,v in sorted(C.items()): print(v,k)
for m in L:
    if m['by']=='open' and 'LUT' not in m['class']: print(m['class'][:12],'|',m['old'][:90],'->',m['new'][:75])
json.dump(L,open('cls2.json','w'))
