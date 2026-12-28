#!/usr/bin/env python3
"""gentrap.py seed n : a random program of nested handlers: PUSHTRAP, POPTRAP, the three RAISEs, division by zero; exceptions pass
through handlers that raise again, and are thrown with any number of words on the stack.  It ends in STOP or, for an odd seed, uncaught."""
import random, sys
R = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); code = []
def w(*a): code.extend(a)
def num(): return R.choice([0, 1, 2, 5, -1, -7, 1000, R.randrange(-2**30, 2**30)])
def raise_():
    if R.random() < .3: w(108, 0); w(108, num()); w(R.choice([113, 114]))     # DIVINT, MODINT by zero
    else: w(103, num()); w(R.choice([91, 91, 146, 147]))
def block(d, caught):          # leaves the stack as it was, unless it raises
    for _ in range(R.randrange(4)):
        r = R.random(); k = R.randrange(5)
        for _ in range(k): w(108, num())
        if r < .5 and d < 6: try_(d + 1, caught)
        elif r < .7 and caught: raise_()
        elif r < .8: w(8, 0) if k else w(109)
        if k: w(19, k)
def try_(d, outer):     # outer: is there a handler outside this one?
    w(89); a = len(code); w(0)
    block(d, True)
    if R.random() < .4: raise_()
    w(90, 84); b = len(code); w(0)
    code[a] = len(code) - a                    # the handler, with the exception in accu
    if R.random() < .3: w(9); block(d, outer); w(19, 1)
    if R.random() < .25 and outer: w(91)
    code[b] = len(code) - b
w(103, 5555, 57, 5)
while len(code) < n: try_(1, False)
if int(sys.argv[1]) % 2: raise_()
w(143)
print('\n'.join(f'{x & 0xffffffff:08x}' for x in code))
