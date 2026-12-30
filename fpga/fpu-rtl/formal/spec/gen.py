# python3 gen.py SEED N: N operations, "op a b" in hexadecimal, op as in fpu_hardfloat.v: exponents close together, cancelling, overflowing or
# underflowing, and significands with long runs of ones and zeros, where rounding is hardest
import random,sys
seed,n=int(sys.argv[1]),int(sys.argv[2]); R=random.Random(seed); M=(1<<52)-1
def frac():
    k=R.randrange(6)
    if k==0: return R.getrandbits(52)
    if k==1: return (R.getrandbits(12)<<R.randrange(41))&M
    if k==2: return (M<<R.randrange(53))&M
    if k==3: return M>>R.randrange(53)
    if k==4: return (1<<R.randrange(52))|R.getrandbits(3)
    return R.getrandbits(26)<<26
def num(e=None):
    if e is None: e=R.choice([0,0,1,2,2045,2046,R.randrange(2047),R.randrange(2047),R.randrange(2047),1023+R.randrange(-60,60)])
    e=max(0,min(2046,e)); return R.getrandbits(1)<<63|e<<52|frac()
out=[]
for i in range(n):
    op=R.choice([0,0,1,1,2,2,2,3,3,4,5,6,7]); a=num(); ea=a>>52&2047
    if R.random()<.02: a=R.choice([0,1<<63,2047<<52,(2047<<52)|1<<51])
    if op in(0,1,5,6,7): b=num(ea+R.choice([0,0,0,1,-1,2,R.randrange(-56,56)])) if R.random()<.8 else num()
    elif op==2: b=num(R.choice([1,2046,-54,-30,-1])+1023*1-ea+R.randrange(-3,4)+ (0)) if R.random()<.5 else num()
    elif op==3: b=num(ea+R.choice([1022,1023,1024,1074,1060,-1023,-1022,0,0,0])+R.randrange(-2,3)) if R.random()<.6 else num()
    else: b=0; a&=~(1<<63) if R.random()<.97 else (1<<64)-1
    if op in (5,6,7) and R.random()<.3: b=a^R.choice([0,0,1,1<<63])
    if R.random()<.02: b=R.choice([0,1<<63,2047<<52,(2047<<52)|1<<51])
    out.append("%d %x %x"%(op,a,b))
    if len(out)>9999: print("\n".join(out)); out=[]
print("\n".join(out))
