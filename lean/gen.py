#!/usr/bin/env python3
"""gen.py seed n : a random straight-line-with-forward-branches program over the arithmetic instructions."""
import random, sys
R = random.Random(int(sys.argv[1])); n = int(sys.argv[2])
edge = [0, 1, -1, 2, -2, 3, 7, 30, 31, 2**30 - 1, -2**30, 2**30 - 2, -2**30 + 1, 46341, -46341]
def num(): return R.choice(edge) if R.random() < .5 else R.randint(-2**30, 2**30 - 1) >> R.randint(0, 29)
prog = []; depth = 0
def w(*a): prog.append([x & 0xffffffff for x in a])
for _ in range(n):
    k = R.random()
    if depth < 2 or k < .28:
        if R.random() < .3: w(R.randint(104, 107))
        else: w(108, num())
        depth += 1
    elif k < .36: w(103, num()) if R.random() < .7 else w(R.randint(99, 102))
    elif k < .43: w(109)
    elif k < .48: w(127, num())
    elif k < .52: w(129)
    elif k < .56: w(129); w(88)
    elif k < .62: prog.append(['br', R.randint(84, 86)])
    elif k < .74: prog.append(['cbr', R.choice([131, 132, 133, 134, 135, 136, 139, 140]), num() & 0xffffffff])
    else:
        op = R.randint(110, 126)
        if op in (118, 119, 120): w(108, R.randint(0, 31)); w(108, num()); w(op); depth += 1  # count, value, shift
        elif op in (113, 114): w(108, num() or 5); w(108, num()); w(op); depth += 1           # divisor not zero
        else: w(op); depth -= 1
# branches go to a later instruction; what is skipped is one CONSTINT, so the stack depth is the same either way
out = []
for i in prog:
    if i[0] == 'br': out += [i[1], 3, 103, num() & 0xffffffff]
    elif i[0] == 'cbr': out += [i[1], i[2], 3, 103, num() & 0xffffffff]
    else: out += i
out.append(143)                                        # STOP
print('\n'.join(f'{x:08x}' for x in out))
