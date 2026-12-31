from recipe import *
from gentab import table
OUTC={121,122,123,124,93,95}
V='(BitVec.setWidth 32 r.accu).sshiftRight 1'
MID={93:['r.imm = 82#32','262139#32 < '+V,'r.imm = 278#32','r.imm = 247#32','r.imm = 356#32'],
     }
def ex(c,op):
    hd='rfl' if '(-3)' not in op else '(show Vm.decode %d#8 = some (%s) from rfl).trans (by rw [show (4294967293#32) = -3 from by decide])'%(c,op)
    op=op.replace('(-3)','4294967293#32')                    # the same word, written out
    g=f'\n    (c : s.opcode = {c}#8)'
    if c==94: g+='\n    (prim : r.imm = 13#32 ∨ r.imm = 12#32 ∨ r.imm = 241#32 ∨ r.imm = 347#32 ∨ r.imm = 58#32 ∨ r.imm = 346#32 ∨ r.imm = 355#32)'
    t=thm(f'EXEC_{c}','EXEC',goal=g,pre=f'  have hd : Vm.decode {c}#8 = some ({op}) := {hd}\n  have hop : r.opcode = {op} := by\n    have := h.opcode; rw [c, hd] at this; exact (Option.some.inj this).symm\n',
      mid=''.join('  all_goals first | (by_cases hc : %s <;> norm [hc]) | skip\n'%x for x in MID.get(c,[]))+('  all_goals (rcases prim with hq | hq | hq | hq | hq | hq | hq <;> try norm [hq])\n' if c==94 else ''),extra=', c, hop'+(', sub12' if c in(45,49) else ''),rec=', Vm.exec_arm, Vm.exec_body',defs=', Vm.alloc_need, Vm.alu, Vm.cmp, Vm.brcmp, num, Option.getD_some, Option.getD_none',out=c in OUTC,prefin='')
    if c in(45,49): t=t.replace('  all_goals try norm [Vm.Heap','  all_goals try simp only [Vm.Sext32, Option.getD_some, BitVec.reduceSignExtend]       # by itself: with the shift in one step simp runs away\n  all_goals try norm [Vm.Heap',1).replace('# by itself','-- by itself')
    return t
if __name__=='__main__':
    L=[]
    for c,op in table():
        open(f'E_{c}.lean','w').write(HEAD+ex(c,op)+'end Net\n'); L.append(f'E_{c}')
    open('execs.txt','w').write("\n".join(L)+"\n"); print(len(L))
