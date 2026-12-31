import json,re,glob,collections,sys
DB='/tmp/xbt/.deps/prjxray-db/virtex7'; seg={}
for f in glob.glob(DB+'/segbits_*.db'):
    if '.origin' in f: continue
    for l in open(f):
        p=l.split()
        if len(p)>1 and not p[1].startswith('<'): seg[p[0]]=[x for x in p[1:]]
def ty(l): t,_,r=l.partition('.'); return re.sub(r'_X\d+Y\d+$','',t),r
def bits(l):
    l=l.strip()
    if not l: return set()
    t,r=ty(l.split(' = ')[0]); out=set()
    if ' = ' in l:
        b=r.split('[')[0]; hi,lo=map(int,re.search(r'\[(\d+):(\d+)\]',r).groups()); v=l.split("'b")[1]
        for i,c in enumerate(v):
            if c=='1':
                k=hi-i
                for nm in (f'{t}.{b}[{k}]',f'{t}.{b}[{k:02d}]',f'{t}.{b}[{k:03d}]'):
                    if nm in seg: out|={x for x in seg[nm] if x[0]!='!'}; break
    else: out|={x for x in seg.get(t+'.'+r,[]) if x[0]!='!'}
    return out
base=open('mini.fasm').read().split('\n'); T=collections.defaultdict(list)
for i,l in enumerate(base):
    if l.strip() and l[0]!='#': T[l.split('.')[0]].append(i)
pl=json.load(open('mini_pl.json')); used={(v['tile'],('SLICEL' if False else '')+'X'+str(int(re.search(r'X(\d+)',v['site'])[1])%2),v['bel']) for v in pl.values() if v.get('site','').startswith('SLICE')}
C=collections.Counter(); L=[json.loads(l) for l in open('res.jsonl')]
for m in L:
    t=m['old'].split('.')[0]; a=set(); b=set()
    for i in T[t]: a|=bits(base[i]); b|=bits(m['new'] if i==m['line'] else base[i])
    m['null']=a==b
    g=re.match(r'\S+?\.SLICE[LM]_(X[01])\.([ABCD]5?FF)\.',m['old']); m['ffused']=None if not g else (t,g[1],g[2]) in used
    C[(m['class'],'caught' if m['caught'] else 'not reported','same bits' if m['null'] else 'bits change')]+=1
for k,v in sorted(C.items()): print(v,k)
print()
for m in L:
    if not m['caught'] and not m['null'] and 'LUT' not in m['class'] and 'pad' not in m['class'] and not m['class'].startswith('route'): print(m['old'][:85],'->',m['new'][:75],'' if m['ffused'] is None else ('USED' if m['ffused'] else 'ff not used'))
print()
for m in L:
    if m['caught'] and 'ZINI' in m['old']: print('caught',m['old'],'->',m['new'],m['diff'][:1],m['ffused'])
json.dump(L,open('cls.json','w'))
