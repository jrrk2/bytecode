#!/usr/bin/env python3
"""genheap.py seed n : a random program over the stack, heap, global, closure and call instructions.  It is
interpreted while it is generated, so that every field read exists and every call is of a closure."""
import random, sys
R = random.Random(int(sys.argv[1])); n = int(sys.argv[2])
sys.setrecursionlimit(10000)
code, bodies, fix = [], [], []
def w(*a): code.extend(a)
class Block:                                            # a block; .fun = (arity, function of (env, args)) in a closure
    def __init__(s, f, tag=0, fun=None): s.f, s.tag, s.fun = f, tag, fun
def num(): return R.choice([0, 1, -1, 5, 2**30 - 1, -2**30]) if R.random() < .3 else R.randint(-2**30, 2**30 - 1) >> R.randint(0, 29)
isb = lambda v: isinstance(v, Block)
stack, glob, accu = [], {}, 0                           # stack[-1] is the top

def body(nfree, first, nfuncs, me):
    """A function's code: some reads of its environment, then return a value.  `first` = its first variable's index."""
    arity = R.choice([1, 1, 2, 3, 4, 5, 7]); out = []
    if arity > 1: out += [41]                           # RESTART
    start = len(out)
    if arity > 1: out += [42, arity - 1]                # GRAB
    extra = 0; res = None
    for _ in range(R.randint(1, 6)):
        r = R.random()
        if r < .6:
            k = R.choice([1] + list(range(first, first + nfree)))
            res = ('env', k); push = R.random() < .5
            if k <= 4 and R.random() < .7: out += [(26 if push else 21) + k - 1]
            else: out += [30 if push else 25, k & 0xffffffff]
        elif r < .85:
            j = R.randrange(nfuncs); d = 3 * (j - me); res = ('fun', j); push = R.random() < .5
            if d in (-3, 0, 3) and R.random() < .7: out += [(49 if push else 45) + (d + 3) // 3]
            else: out += [52 if push else 48, d & 0xffffffff]
        else:
            k = R.randrange(arity + extra); res = ('acc', k - extra); push = R.random() < .5
            if push: out += [18, k + 1]; 
            else: out += [8, k]
            if k < extra: res = None
        if push: extra += 1
        if res is None: res = ('int', 7); out += [103, 7]
    out += [40, arity + extra]                          # RETURN
    return arity, start, out, res

def call(f, args):
    """What calling closure f gives."""
    while True:
        ar, res = f.fun
        if len(args) < ar: return Block([None] * (3 + len(args)), 247, (ar - len(args), lambda e, a, f=f, args=args: f.fun[1](f, args + a)))
        v = res(f, args[:ar]); args = args[ar:]
        if not args: return v
        if not (isb(v) and v.fun): return None          # this program would apply a number
        f = v

def result(res, group, me):
    k, x = res
    if k == 'int': return lambda e, a: x
    if k == 'acc': return lambda e, a: a[x]
    if k == 'fun': return lambda e, a: group[x]
    return lambda e, a: e.f[x]

def item(i): return accu if i == 0 else stack[-i]
def drop(i):
    if i > 0: del stack[len(stack) - i:]
for _ in range(n):
    r = R.random()
    if len(stack) < 2 or (r < .12 and len(stack) < 300): 
        v = num(); w(108, v & 0xffffffff); stack.append(accu); accu = v
    elif r < .27:
        k = min(R.choice([R.randrange(9), R.randrange(300)]), len(stack) - 1); push = R.random() < .5
        if push: stack.append(accu); k = min(k, len(stack) - 1)
        w(*([(10 if push else 0) + k] if k < 8 and R.random() < .8 else [18 if push else 8, k])); accu = stack[-1 - k]
    elif r < .30: w(9); stack.append(accu)
    elif r < .34:
        k = R.randint(0, min(6, len(stack))); w(19, k); drop(k)
    elif r < .37:
        k = R.randrange(len(stack)); w(20, k); stack[-1 - k] = accu; accu = 0
    elif r < .45:
        size = R.choice([1, 2, 3, R.randint(1, 9), R.randint(1, 40)]); size = min(size, len(stack) + 1); tag = R.randint(0, 245)
        w(*([62 + size, tag] if size <= 3 and R.random() < .8 else [62, size, tag]))
        accu = Block([item(i) for i in range(size)], tag); drop(size - 1)
    elif r < .48:
        push = R.random() < .5; tag = R.choice([0, R.randint(0, 245)])
        w(*([60 if push else 58] if tag == 0 and R.random() < .5 else [61 if push else 59, tag]))
        if push: stack.append(accu)
        accu = Block([], tag)
    elif r < .58:
        if not (isb(accu) and accu.f and accu.fun is None): w(99); accu = 0; continue
        k = R.randrange(len(accu.f)); w(*([67 + k] if k < 4 and R.random() < .8 else [71, k])); accu = accu.f[k]
    elif r < .65:
        if not (isb(accu) and accu.f and accu.fun is None): w(100); accu = 1; continue
        k = R.randrange(len(accu.f)); w(*([73 + k] if k < 4 and R.random() < .8 else [77, k])); accu.f[k] = stack.pop(); accu = 0
    elif r < .69: g = R.randrange(8000); w(57, g); glob[g] = accu; accu = 0
    elif r < .73 and glob:
        g = R.choice(list(glob)); push = R.random() < .5; w(54 if push else 53, g)
        if push: stack.append(accu)
        accu = glob[g]
    elif r < .77:
        gs = [g for g, v in glob.items() if isb(v) and v.f and v.fun is None]
        if not gs: continue
        g = R.choice(gs); k = R.randrange(len(glob[g].f)); push = R.random() < .5; w(56 if push else 55, g, k)
        if push: stack.append(accu)
        accu = glob[g].f[k]
    elif r < .79: w(92)
    elif r < .84:                                       # SWITCH, on whatever accu holds
        consts, blocks = R.randint(0, 9), R.randint(0, 4)
        if isb(accu): blocks = max(blocks, accu.tag + 1); at = consts + accu.tag
        else:
            if not 0 <= accu < 100: accu = R.randint(0, 30); w(103, accu)
            consts = max(consts, accu + 1); at = accu
        t = consts + blocks; w(87, blocks << 16 | consts); w(*[t + 2 if i == at else t for i in range(t)]); w(103, num() & 0xffffffff)
    else:                                               # make closures, and call one of them
        many = R.random() < .5; f = R.randint(1, 5) if many else 1
        nfree = min(R.randint(0, 6), len(stack) + 1); group = []; free = [item(i) for i in range(nfree)]
        parts = [body(nfree, (3 * (f - me) - 1), f, me) for me in range(f)]
        for me, (ar, start, out, res) in enumerate(parts):
            group.append(Block({**{1: 3 * (f - me) - 1}, **{3 * (f - me) - 1 + i: v for i, v in enumerate(free)}}, 249 if me else 247))
        for me, (ar, start, out, res) in enumerate(parts): group[me].fun = (ar, result(res, group, me))
        if many or R.random() < .3:
            w(44, f, nfree); base = len(code)
            for ar, start, out, res in parts: fix.append((len(code), base, len(bodies), start)); bodies.append(out); w(0)
            drop(nfree - 1); stack += group; accu = group[0]; m = R.randrange(f); w(8, f - 1 - m); accu = group[m]
        else:
            w(43, nfree); fix.append((len(code), len(code), len(bodies), parts[0][1])); bodies.append(parts[0][2]); w(0)
            drop(nfree - 1); accu = group[0]
        w(57, 8100); glob[8100] = accu; c = accu; accu = 0     # keep it while the arguments go on the stack
        nargs = R.randint(1, 9)
        args = [num() if R.random() < .5 or not stack else R.choice(stack) for _ in range(nargs)]
        v = call(c, args)
        while v is None: args.pop(); v = call(c, args)
        nargs = len(args)
        framed = nargs > 3 or R.random() < .4
        if framed: w(31); ret = len(code); w(0); stack += [0, 0, 0]
        for i in range(nargs - 1, -1, -1):
            a = args[i]; at = next((k for k in range(len(stack)) if stack[-1 - k] is a), None) if isb(a) else None
            if at is None: w(103, a & 0xffffffff)
            else: w(8, at)
            w(9); stack.append(a)
        w(53, 8100)
        if framed: w(32, nargs); code[ret] = len(code) - ret; drop(nargs + 3)
        else: w(32 + nargs); drop(nargs)
        accu = v
w(143)
at = []
for b in bodies: at.append(len(code)); w(*b)
for pos, base, b, start in fix: code[pos] = at[b] + start - base & 0xffffffff
print('\n'.join(f'{x & 0xffffffff:08x}' for x in code))
