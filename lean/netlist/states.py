from recipe import *
import os
skip={"EXEC","UNCAUGHT","OUTSIDE","OUT_OF_MEMORY","STACK_OVERFLOW"}
L=[s for s in num if s not in skip]
O=[]
def put(s,t):
    open('S_%s.lean'%s,'w').write(HEAD.replace('import Norm','import SetImm').replace('vm_edge)','vm_edge has_imm8 has_imm16 set_first set_last)')+t+'end Net\n')
    O.append(s)
for s in L:
    if s=='FETCH': t=thm('FETCH',s,goal='\n    (known : ∃ op, Vm.decode (s.code_rdata.setWidth 8) = some op)',cases='  obtain ⟨op, hop⟩ := known\n',extra=', hop')
    elif s in('DECIDE_IMM','FETCH_IMM'):
        # the opcode decides: these split on it, for the few registers where it matters.  DECIDE_IMM in three parts, for the memory it takes.
        for k,hy in enumerate([('has_imm8 r.opcode = true',),('¬has_imm8 r.opcode = true','has_imm16 r.opcode = true'),('¬has_imm8 r.opcode = true','¬has_imm16 r.opcode = true')] if s=='DECIDE_IMM' else [()]):
            hs=['ha','hb'][:len(hy)]; nm=s+('_%d'%(k+1) if hy else '')
            t=thm(nm,s,goal=''.join('\n    (%s : %s)'%p for p in zip(hs,hy)),cases='' if hy else '  by_cases ha : s.code_valid = 1#1\n',extra=''.join(', '+h for h in hs or ['ha']),rec=', '+open('setimm.txt').read())
            a="  all_goals try (first | easy | exact h.opcode | exact h.nsm_real | exact h.bn_real)\n"
            assert t.count(a)==2
            t=t.replace(a,a+("  all_goals revert %s\n"%' '.join(hs) if hy else "")+"  all_goals each_code h.opcode\n  all_goals try norm [has_imm8, has_imm16, true_implies, false_implies, implies_true, num]\n"+a,1)
            put(nm,t)
        continue
    else: t=thm(s,s,prefin='  all_goals try exact (set_app _ _ (by omega)).symm\n' if s=='DIV_ITER' else '',mid={'GC_ROOT':'  all_goals phases r.gc.phase\n','ALLOC_FIELD':'  all_goals pairs r.alloc_phase\n','STRGET_READ':'  all_goals pairs r.str_byte\n','BYTESET_RMW':'  all_goals pairs r.str_byte\n','GC_ROOT_WB':'  all_goals phases r.gc.phase\n','GC_CHECK':'  all_goals phases r.gc.chk_ph\n'}.get(s,''),out=s=='CMP_TAG',goal='\n    ' if s=='CMP_TAG' else '')
    put(s,t)
put('FETCH_NONE',thm('FETCH_NONE','FETCH',goal='\n    (no : Vm.decode (s.code_rdata.setWidth 8) = none)',extra=', no',out=True))
L=O
open('states.txt','w').write("\n".join('S_'+s for s in L)+"\n"); print(len(L))
