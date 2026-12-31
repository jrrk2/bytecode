import json,subprocess,collections
N='200000'; ref=subprocess.run(['obj/Vfabric',N],capture_output=True,text=True).stdout
C=collections.Counter(); seen={}
import os
for l in subprocess.run(['obj/Vfabric',N],capture_output=True,text=True,env={**os.environ,'SEEN':'1'}).stdout.split('\n'):
    if l.startswith('seen'): _,n,a,b=l.split(); seen[n]=(int(a,16),int(b,16))
out=[]
for l in open('/tmp/mut/res.jsonl'):
    m=json.loads(l)
    if 'LUT' not in m['class']: continue
    a,b=m['old'],m['new']; p=a.split(' = ')[0].split('.'); x,y=a.split("'b")[1],b.split("'b")[1]; i=63-[k for k in range(64) if x[k]!=y[k]][0]
    n=f'{p[0]}_{p[1]}_{p[2][0]}'; r=subprocess.run(['obj/Vfabric',N,n,str(i)],capture_output=True,text=True).stdout
    if 'NO SUCH' in r: s='no such column'
    else: s='simulation differs' if r!=ref else 'simulation same'
    reach=n in seen and ((seen[n][0]|seen[n][1])>>i&1)
    C[('LVS differs' if m['caught'] else 'LVS equal',s,'address occurs' if reach else 'address never occurs')]+=1; m.update(sim=s,reach=bool(reach),lut=n,bit=i); out.append(m)
for k,v in sorted(C.items()): print(v,k)
json.dump(out,open('adj.json','w'))
