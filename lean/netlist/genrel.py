import os, re
rtl=open(os.environ['LEAN_REPO']+'/VmProof/Rtl.lean').read()
enum=re.sub(r'//[^\n]*','',open(os.environ['LEAN_REPO']+'/../state_rtl_complete.h').read()); names=re.findall(r'\bS_(\w+)\b',enum); names=[n for i,n in enumerate(names) if n not in names[:i]]
st=[x for x in re.findall(r'\|\s*([A-Z_0-9]+)',re.sub(r'--[^\n]*','',rtl[rtl.index('inductive St'):rtl.index('deriving DecidableEq, Repr')]))]
code={n:i for i,n in enumerate(names)}
miss=[s for s in st if s not in code]; print("states of the model with no code in the RTL:",miss)
alias={'BOUND_ERROR':'BOUND_ERROR'}
f=dict(re.findall(r'^  (\w+) : ([^\n]*?)(?:\s+--.*)?$',rtl[rtl.index('structure Rtl where'):rtl.index('/-- `Val_int`')],re.M))
g=dict(re.findall(r'^  (\w+) : ([^\n]*?)(?:\s+--.*)?$',rtl[rtl.index('structure Gc where'):rtl.index('structure Rtl where')],re.M))
net=open('Net.lean').read(); S=dict(re.findall(r'^  (\w+) : (BitVec [^\n]*)$',net[net.index('structure S where'):net.index('@[net] def')],re.M))
def reg(n):
    for c in (n+'_q',n):
        if c in S: return 's.'+c
    return None
out=[]
gm={'val':'gc_val','new':'gc_new','hdr':'gc_hdr','size':'gc_size','rd':'gc_rd','wr':'gc_wr','j':'gc_j','i':'gc_i','need':'gc_need','phase':'gc_phase','obj':'gc_obj','semi':'gc_semi','free':'gc_free','scan':'gc_scan'}
for n,t in f.items():
    if n in('state','opcode','gc'): continue
    l=reg(n)
    if n in('st_rd_a','st_rd_b','hm_rd_a','gm_rd_a'): l='%s s'%n
    if not l: raise SystemExit('no register for '+n)
    r='r.'+n
    if t.strip()=='Bool': r='BitVec.ofBool '+r
    if t.strip()=='St': r='num '+r
    out.append((n,l,r))
for n,t in g.items():
    l=reg(gm.get(n,n)) or reg('gc_'+n)
    if n=='hm_rd_b': l='hm_rd_b s'
    if not l: raise SystemExit('no register for gc.'+n)
    r='r.gc.'+n
    if t.strip()=='Bool': r='BitVec.ofBool '+r
    out.append(('gc_'+n,l,r))
with open('Rel.lean','w') as o:
    p=lambda s='':o.write(s+'\n')
    p('import Cat\nimport VmProof.Rtl\n/- The netlist and the hand-written model: which register stands for which.  Made by genrel.py. -/\nset_option linter.all false\nnamespace Net\nopen Vm (Rtl St vm_edge)')
    p('/-- The code of a state, from state_rtl_complete.h.  OUTSIDE is an end of the model, not a state of the RTL; UNCAUGHT is S_DONE with uncaught_exn set. -/\ndef num : St → BitVec 7')
    for s in st: p('  | .%s => %d#7'%(s,4 if s=='UNCAUGHT' else code.get(s,127)))
    p('\n/-- `r` says what the netlist\'s state `s` is. -/\nstructure Rel (s : S) (r : Rtl) : Prop where')
    p('  state : s.state_q = num r.state\n  opcode : Vm.decode s.opcode = some r.opcode\n  halted : s.halted = 0#1\n  dead : s.ecc_dead = 0#1\n  uncaught : s.uncaught_exn = BitVec.ofBool (decide (r.state = .UNCAUGHT))\n  nsm_real : r.next_state_after_mem ≠ .UNCAUGHT\n  bn_real : r.bound_next ≠ .UNCAUGHT')
    for n,l,r in out: p('  %s : %s = %s'%(n,l,r))
    p('end Net')
print(len(out)+5,"equations; registers of the netlist not in the model:",[k for k in S if not any(('s.'+k)==l for _,l,_ in out)])
