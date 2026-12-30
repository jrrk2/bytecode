#!/usr/bin/env python3
"""semtest.py outdir n seed : n random well-typed programs, as progs.txt (for `comptest eval`), as an OCaml program
progs.ml (whose operators wrap to 31 bits; the control flow, scoping and assignments are OCaml's own), and as phrases for the REPL, repl.txt."""
import random, sys, os
out, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); random.seed(seed); os.makedirs(out, exist_ok=True)
A = ["+", "-", "*", "/", "mod", "land", "lor", "lxor", "lsl", "lsr"]; C = ["=", "<>", "<", "<=", ">", ">="]
fresh = [0]
def isfn(t): return isinstance(t, tuple) and t[0] == "fn"
def const():
    return random.choice([0, 1, 2, 3, 4, 7, 9, 100, 20000000, 1073741823, 16777216]) if random.random() < .3 else random.randrange(9)
def pick(env, t): return random.choice([x for x, u in env if u == t and next(v for y, v in env if y == x) == t])
def ftype(d=1):   # a function type: arguments, result (perhaps a function itself)
    a = tuple(random.choice(["int", "int", "int", "bool"]) if random.random() < .8 or d == 0 else ftype(0) for _ in range(random.choice([1, 1, 2, 2, 3, 4, 5])))
    return ("fn", a, random.choice(["int", "int", "bool"]) if random.random() < .8 or d == 0 else ftype(0))
def visible(env):
    seen = {}
    for x, u in env: seen.setdefault(x, u)
    return seen.items()
def curry(t):    # all the arguments it can take, and what is left then
    return (t[1] + curry(t[2])[0], curry(t[2])[1]) if isfn(t) else ((), t)
def match(ft, t):   # how many arguments make ft into t, if any
    n = 0
    while True:
        if ft == t: return n
        if not isfn(ft): return None
        a, n = ft[1], n + 1
        ft = ("fn", a[1:], ft[2]) if len(a) > 1 else ft[2]
def joined(p, sep=" "): return p[0], sep.join(p[1]), sep.join(p[2])
def call(d, t, env):
    c = [(x, u, match(u, t)) for x, u in visible(env) if isfn(u) and match(u, t)]
    if not c: return None
    x, u, n = random.choice(c); a = [gen(d-2, y, env) for y in curry(u)[0][:n]]
    f = lambda i: "(%s %s)" % (x, " ".join(y[i] if y[i][0] == "(" or y[i].isalnum() else "(" + y[i] + ")" for y in a))
    return ("A %d V %s %s" % (n, x, " ".join(y[0] for y in a)), f(1), f(2))
def lam(d, t, env):
    ps = [random.choice(["x", "y", "z", "u", "v", "n"] if not isfn(u) else ["f", "g", "h"]) for u in t[1]]
    if random.random() < .9: ps = [p + str(i) if p in ps[:i] else p for i, p in enumerate(ps)]     # now and then, two parameters with the same name
    b = gen(d-1, t[2], list(zip(ps, t[1]))[::-1] + env); return ps, b
def rec(d, t, env):   # let rec f n ... = if n <= 0 then ... else ... (f (n - 1) ...) ..., perhaps with a second function
    k = random.choice([1, 1, 2]); names = random.sample(["f", "g", "h"], k); ts = []
    for _ in names: q = ftype(0); ts.append(("fn", ("int",) + q[1], q[2]))
    e2 = list(zip(names, ts)) + env; ds = []
    for (nm, u) in zip(names, ts):
        ps = ["n"] + [random.choice("xyzuv") + str(i) for i in range(len(u[1]) - 1)]; e3 = list(zip(ps, u[1]))[::-1] + e2
        inner = [(x, y) for x, y in e3 if x not in names]
        base = gen(d-2, u[2], inner); q = random.randrange(k); w = ts[q]
        a = [("O - V n I 1", "(n - 1)", "(n - 1)")] + [gen(d-3, y, inner) for y in w[1][1:]]
        cl = ("A %d V %s %s" % (len(a), names[q], " ".join(y[0] for y in a)),) + tuple("(%s %s)" % (names[q], " ".join("(" + y[i] + ")" for y in a)) for i in (1, 2))
        if w[2] != u[2]: cl = tuple(f % (cl[i], ) for i, f in enumerate(["? %s I 1 I 2" if u[2] == "int" else "O < %s I 3", "(if %s then 1 else 2)" if u[2] == "int" else "(%s < 3)"] + ["(if %s then 1 else 2)" if u[2] == "int" else "(%s < 3)"]))
        if random.random() < .5:    # not a tail call
            z = gen(d-3, u[2], inner); cl = ("L z %s %s" % (cl[0], "O + V z %s" % z[0] if u[2] == "int" else "O = V z %s" % z[0]),) + tuple("(let z = %s in %s)" % (cl[i], "(z + %s)" % z[i] if u[2] == "int" else "(z = %s)" % z[i]) for i in (1, 2))
            if "V z" in z[0]: return None
        ds.append((nm, ps, ("? O <= V n I 0 %s %s" % (base[0], cl[0]),) + tuple("(if n <= 0 then %s else %s)" % (base[i], cl[i]) for i in (1, 2))))
    env = [(x, y) for x, y in env if x not in names]
    q = random.randrange(k); w = ts[q]; a = [("I %d" % j, str(j), str(j)) for j in [random.randrange(12)]] + [gen(d-3, y, env) for y in w[1][1:]]
    cl = ("A %d V %s %s" % (len(a), names[q], " ".join(y[0] for y in a)),) + tuple("(%s %s)" % (names[q], " ".join("(" + y[i] + ")" for y in a)) for i in (1, 2))
    v = "p" if w[2] == "bool" else "x"; b = gen(d-1, t, [(v, w[2])] + env)
    f = lambda i: "(let rec %s in let %s = %s in %s)" % (" and ".join("%s %s = %s" % (nm, " ".join(ps), e[i]) for nm, ps, e in ds), v, cl[i], b[i])
    return ("R %d %s L %s %s %s" % (k, " ".join("%s P %d %s %s" % (nm, len(ps), " ".join(ps), e[0]) for nm, ps, e in ds), v, cl[0], b[0]), f(1), f(2))
# Data: constructors with their arguments, records with their fields, tuples.
CT = {"t": [("A", ()), ("B", ("int",)), ("C", ("int", "bool")), ("D", ()), ("E", ("t", "int", "l"))], "l": [("[]", ()), ("::", ("int", "l"))], "o": [("None", ()), ("Some", ("s",))],
      "v": [("V0", ("int",)), ("V1", ("bool",)), ("V2", ("int", "l")), ("V3", ("t",)), ("V4", ("int", "int", "bool", "int", "int")), ("V5", (("tup", ("int", "bool")),)), ("V6", ("o",))]}
RT = {"s": [("u", "int"), ("w", "bool")], "r": [("f%d" % i, x) for i, x in enumerate(["int", "bool", "l", "int", "s", "int"])]}
ARR = [("arr", u) for u in ["int", "int", "bool", "str", ("arr", "int"), "t", "s"]]
DATA = list(CT) + list(RT) + ARR + ["str", "str", "str", "by", "exn", ("tup", ("int", "bool")), ("tup", ("t", "int", "l")), ("tup", ("bool", "bool"))]
def isdata(t): return t in ("exn", "str", "by") or t in CT or t in RT or (isinstance(t, tuple) and t[0] in ("tup", "arr"))
# Strings and arrays, and the primitives for them
TEXTS = [b"", b"a", b"abc", b"abcd", b"hello", b"index out of bounds", b"\\\n\xff\x00\"", b"abd"]
def text():
    s = random.choice(TEXTS); x = '"' + "".join("\\x%02x" % c if c < 32 or c > 126 or c in b'\\"' else chr(c) for c in s) + '"'
    return "ST %d %s" % (len(s), " ".join(map(str, s))), x, x
def index(d, env):
    if random.random() < .75: k = random.randrange(6); return "I %d" % k, str(k), str(k)
    return gen(min(d, 2), "int", env)
def prim(p, f, a): g = lambda i: "(%s %s)" % (f, " ".join("(" + x[i] + ")" for x in a)); return "PM %s %d %s" % (p, len(a), " ".join(x[0] for x in a)), g(1), g(2)
CAT = ("A 2 P 2 a b L n PM strlen 1 V a L m PM strlen 1 V b L r PM create 1 O + V n V m L _ U i I 0 O - V n I 1 PM bset 3 V r V i PM strget 2 V a V i "
       "L _ U i I 0 O - V m I 1 PM bset 3 V r O + V n V i PM strget 2 V b V i PM same 1 V r %s %s")     # Concat.lean's
def fresh_bytes(d, env):   # new bytes, some of them set
    if random.random() < .04: k = random.choice([-1, 262140, 1073741823]); return prim("create", "cb", [("I %d" % k, "(%d)" % k, "(%d)" % k)])
    k = random.choice([0, 1, 2, 3, 4, 5, 6, 8, 9]); x = random.choice("st"); e = prim("create", "cb", [("I %d" % k,) + (str(k),) * 2]); l = [change(d-1, x, random.randrange(k) if k and random.random() < .93 else far(k), [(x, "by")] + env) for _ in range(random.randrange(4))]
    f = lambda i: "(let %s = %s in %s%s)" % (x, e[i], "".join(("ignore " if i == 1 else "") + y[i] + "; " for y in l), x)
    return "L %s %s %s V %s" % (x, e[0], " ".join("L _ " + y[0] for y in l), x), f(1), f(2)
def far(k): return random.choice([-1, k, k + 1, k + 4, 65536, 1073741823, -1073741824])   # outside k bytes
def change(d, x, j, env): return prim("bset", "bset", [("V " + x, x, x), ("I %d" % j,) + (str(j),) * 2, gen(d, "int", env) if random.random() < .5 else (lambda c: ("I %d" % c,) + (str(c),) * 2)(random.randrange(97, 100))])
def bytes_(d, env):   # those of some expression, one of them set if it is there
    if d < 2 or random.random() < .5: return fresh_bytes(d, env)
    x = random.choice("st"); a = gen(d-1, "by", env); j = random.randrange(5); q = change(d-2, x, j, [(x, "by")] + env)
    if random.random() < .3: f = lambda i: "(let %s = %s in %s%s; %s)" % (x, a[i], "ignore " if i == 1 else "", q[i], x); return "L %s %s L _ %s V %s" % (x, a[0], q[0], x), f(1), f(2)   # there or not
    f = lambda i: "(let %s = %s in %s(if %d < blen %s then %s else 0); %s)" % (x, a[i], "ignore " if i == 1 else "", j, x, q[i], x)
    return "L %s %s L _ ? O < I %d PM strlen 1 V %s %s I 0 V %s" % (x, a[0], j, x, q[0], x), f(1), f(2)
def string_(d, env):
    q = random.random()
    if d < 2 or q < .4: return text()
    if q < .7: a, b = gen(d-1, "str", env), gen(d-1, "str", env); f = lambda i: "(cat (%s) (%s))" % (a[i], b[i]); return CAT % (a[0], b[0]), f(1), f(2)
    if q < .85: return prim("same", "b2s", [gen(d-1, "by", env)])
    # a string made of bytes that change afterwards
    x, y = "s", "t"; a = gen(d-1, "by", env); j = random.randrange(5); w = change(d-2, x, j, [(y, "str"), (x, "by")] + env); f = lambda i: "(let s = %s in let t = b2s s in %s(if %d < blen s then %s else 0); t)" % (a[i], "ignore " if i == 1 else "", j, w[i])
    return "L s %s L t PM same 1 V s L _ ? O < I %d PM strlen 1 V s %s I 0 V t" % (a[0], j, w[0]), f(1), f(2)
def element(d, t, env):   # an element of type t of some array, which has perhaps been changed
    u = ("arr", t); a = gen(d-1, u, env)
    if random.random() < .5: return prim("arrget", "Array.get", [a, index(d-1, env)])
    x = random.choice("st"); e2 = [(x, u)] + env; q = prim("arrset", "aset", [("V " + x, x, x), index(d-2, e2), gen(d-2, t, e2)]); b = gen(d-1, t, e2) if random.random() < .5 else prim("arrget", "Array.get", [("V " + x, x, x), index(d-2, e2)])
    f = lambda i: "(let %s = %s in ignore %s; %s)" % (x, a[i], q[i], b[i]) if i == 1 else "(let %s = %s in %s; %s)" % (x, a[i], q[i], b[i]); return "L %s %s L _ %s %s" % (x, a[0], q[0], b[0]), f(1), f(2)
def con(c, a):   # a: list of triples
    if c == "::": f = lambda i: "(%s :: %s)" % (a[0][i], a[1][i])
    elif not a: f = lambda i: c
    else: f = lambda i: "(%s (%s))" % (c, ", ".join(x[i] for x in a))
    return ("C %s %d %s" % (c, len(a), " ".join(x[0] for x in a)), f(1), f(2))
def recd(l): f = lambda i: "{ " + "; ".join("%s = %s" % (x, y[i]) for x, y in l) + " }"; return " ".join("%s %s" % (x, y[0]) for x, y in l), f(1), f(2)
# the predefined exceptions: name, number, argument
EX = [("Not_found", 6, 0), ("End_of_file", 4, 0), ("Division_by_zero", 5, 0), ("Stack_overflow", 8, 0), ("Out_of_memory", 0, 0), ("Sys_blocked_io", 9, 0), ("Failure", 2, 1), ("Sys_error", 1, 1), ("Invalid_argument", 3, 1), ("Match_failure", 7, 1)]
def exn():
    c, k, a = random.choice(EX[:-1]); s = text(); f = lambda i: "(%s%s)" % (c, " " + s[i] if a else ""); return ("TU 2 X %d %s" % (k, s[0]) if a else "X %d" % k, f(1), f(2))
def raising(d, env):
    e = exn() if random.random() < .7 else data(d-1, "exn", env); return ("RA " + e[0], "(raise %s)" % e[1], "(raise %s)" % e[2])
def trying(d, t, env):
    a = gen(d-1, t, env); l = random.sample(EX, random.choice([0, 1, 1, 2, 3])); named = [e[1] in (1, 2, 3) and random.random() < .5 for e in l]; hs = [gen(d-2, t, [("s", "str")] + env if m else env) for m in named]; last = gen(d-2, t, env) if not l or random.random() < .5 else None
    if not l: p = "TR _ %s %s" % (a[0], last[0])
    else: p = "TR _exn %s %s %s" % (a[0], " ".join("? XI %d V _exn %s%s" % (e[1], "L s XA V _exn " if m else "", h[0]) for e, h, m in zip(l, hs, named)), last[0] if last else "RA V _exn")
    # Match_failure's argument, a place in the source, is not looked at
    f = lambda i: "(try %s with %s%s)" % (a[i], "Timeout -> raise Timeout | " if i == 1 else "", " | ".join([e[0] + (" s" if m else " _" if e[2] else "") + " -> " + h[i] for e, h, m in zip(l, hs, named)] + (["_ -> " + last[i]] if last else [])))
    return (p, f(1), f(2))
def data(d, t, env):
    c = [x for x, u in visible(env) if u == t]; q = random.random()
    if c and (q < .35 or d <= 0): x = random.choice(c); return ("V " + x, x, x)
    if d > 1 and q < .6:
        if q < .42: return let(d, t, env)
        if q < .48: return ite(d, t, env)
        return matching(d, t, env)
    if t == "exn": return exn()
    if d > 1 and q > .85 and ("arr", t) in ARR: return element(d, t, env)
    if t == "str": return string_(d, env)
    if t == "by": return bytes_(d, env)
    if isinstance(t, tuple) and t[0] == "arr":
        if random.random() < .4:
            k = random.choice([0, 1, 2, 3, 5, 5, 9]) if random.random() < .95 else -1
            n = ("I %d" % k, "(%d)" % k, "(%d)" % k); return prim("make", "make", [n, gen(d-1, t[1], env)])
        a = [gen(d-1, t[1], env) for _ in range(random.choice([0, 1, 2, 3, 3, 4]))]; f = lambda i: "[| " + "; ".join(x[i] for x in a) + "|]"; return "AL %d %s" % (len(a), " ".join(x[0] for x in a)), f(1), f(2)
    if d > 1 and q > .97: return raising(d, env)
    if d > 1 and q > .93: return trying(d, t, env)
    if t in CT:
        cs = CT[t] if d > 0 else [x for x in CT[t] if not any(isdata(y) for y in x[1])]; c, a = random.choice(cs)
        if c == "Some" and d <= 0: c, a = "None", ()
        return con(c, [gen(d-1, u, env) for u in a])
    if t in RT:
        fs = RT[t]
        if d > 1 and random.random() < .3:   # { e with ... }
            b = gen(d-1, t, env); l = random.sample(fs, random.randrange(1, max(2, len(fs)))); p, x, y = recd([(f, gen(d-2, u, env)) for f, u in l])
            return ("WI %s %d %s" % (b[0], len(l), p), "{ (%s) with %s" % (b[1], x[1:]), "{ (%s) with %s" % (b[2], y[1:]))
        l = random.sample(fs, len(fs)); p, x, y = recd([(f, gen(d-1, u, env)) for f, u in l]); return ("RE %d %s" % (len(l), p), x, y)
    a = [gen(d-1, u, env) for u in t[1]]; f = lambda i: "(" + ", ".join(x[i] for x in a) + ")"; return ("TU %d %s" % (len(a), " ".join(x[0] for x in a)), f(1), f(2))
def pat(d, t, names):   # (prefix, text), and what it binds, in names
    q = random.random()
    if q < .22 or (d <= 0 and q < .4): return "_", "_"
    if q < .45 or d <= 0 or isinstance(t, tuple) and t[0] == "fn":
        x = random.choice("xyzpwabcst") + (str(len(names)) if random.random() < .5 or len(names) else ""); names.append((x, t)); return "PV " + x, x
    if t in ("exn", "str", "by") or t[0] == "arr": return "_", "_"
    if t == "int": k = random.choice([0, 1, 2, 3, 4, 5]); return "PI %d" % k, str(k)
    if t == "bool": return random.choice([("PB 1", "true"), ("PB 0", "false")])
    if t in CT: return cpat(d, random.choice(CT[t]), names)
    if t in RT:
        l = random.sample(RT[t], random.randrange(1, len(RT[t]) + 1)); a = [(f, pat(d-1, u, names)) for f, u in l]
        return "PR %d %s" % (len(a), " ".join(f + " " + x[0] for f, x in a)), "{ " + "; ".join(f + " = " + x[1] for f, x in a) + " }"
    a = [pat(d-1, u, names) for u in t[1]]; return "PT %d %s" % (len(a), " ".join(x[0] for x in a)), "(" + ", ".join(x[1] for x in a) + ")"
def cpat(d, c, names):
    c, us = c; a = [pat(d-1, u, names) for u in us]
    return "PC %s %d %s" % (c, len(a), " ".join(x[0] for x in a)), c if not a else "(%s :: %s)" % (a[0][1], a[1][1]) if c == "::" else "(%s (%s))" % (c, ", ".join(x[1] for x in a))
def matching(d, t, env):
    u = random.choice(DATA + ["t", "t", "l", "v", "v", "int"]); e = gen(d-1, u, env); arms = []; k = random.randrange(1, 6)
    if u in CT and random.random() < .6:   # one arm for each constructor, or so
        cs = random.sample(CT[u], random.randrange(1, len(CT[u]) + 1)); cs += [random.choice(cs) for _ in range(random.randrange(2))]
        ps = [(lambda n: (cpat(2, c, n), n))([]) for c in cs]
    else: ps = [(lambda n: (pat(3, u, n), n))([]) for _ in range(k)]
    if random.random() < .8: ps.append((lambda n: (pat(0, u, n), n))([]))
    for (p, n) in ps:
        e2 = n[::-1] + env; b = gen(d-2, t, e2); g = gen(d-2, "bool", e2) if random.random() < .25 else None
        arms.append((p[0] + (" 1 %s " % g[0] if g else " 0 ") + b[0],) + tuple(p[1] + (" when " + g[i] if g else "") + " -> " + b[i] for i in (1, 2)))
    # ocamlc evaluates a tuple that is matched at once from the left, and comp.ml from the right, like any other (OCaml leaves it open)
    f = lambda i: "(match %s with %s)" % ("(let l_ = %s in l_)" % e[1] if i == 1 else e[2], " | ".join(a[i] for a in arms))
    return ("M %s %d %s" % (e[0], len(arms), " ".join(a[0] for a in arms)), f(1), f(2))
def gen(d, t, env):   # (prefix, OCaml, REPL)
    if isdata(t): return data(d, t, env)
    if d > 1:
        q = random.random()
        if q < .14: return matching(d, t, env)
        if q > .97: return raising(d, env)
        if q > .89: return trying(d, t, env)
        if q > .8 and not isfn(t):
            if q > .85 or t not in ("int", "bool"): return element(d, t, env) if ("arr", t) in ARR else let(d, t, env)
            if t == "bool": return prim("streq", "seq", [gen(d-1, "str", env), gen(d-1, "str", env)])
            if q < .82: return prim("strlen", "String.length", [gen(d-1, "str", env)])
            if q < .827: return prim("strlen", "blen", [gen(d-1, "by", env)])
            if q < .834:
                if random.random() < .4: return prim("bget", "bget", [gen(d-1, "by", env), index(d-1, env)])
                a = gen(d-1, "by", env); j = random.randrange(5); f = lambda i: "(let s = %s in if %d < blen s then bget s %d else 0)" % (a[i], j, j)
                return "L s %s ? O < I %d PM strlen 1 V s PM bget 2 V s I %d I 0" % (a[0], j, j), f(1), f(2)
            if q < .84: return prim("strget", "sget", [gen(d-1, "str", env), index(d-1, env)])
            return prim("arrlen", "Array.length", [gen(d-1, random.choice(ARR), env)])
        if q < .2:     # a field
            f, r = random.choice([(f, r) for r in RT for f, u in RT[r] if u == t] or [(None, None)])
            if f: a = gen(d-1, r, env); return ("G %s %s" % (f, a[0]), "(%s).%s" % (a[1], f), "(%s).%s" % (a[2], f))
        if q < .25:    # a record that is changed, and then used
            r = random.choice(list(RT)); x = random.choice("st"); a = gen(d-1, r, env); e2 = [(x, r)] + env; f, u = random.choice(RT[r]); v = gen(d-2, u, e2); b = gen(d-1, t, e2)
            g = lambda i: "(let %s = %s in %s.%s <- %s; %s)" % (x, a[i], x, f, v[i], b[i]); return ("L %s %s L _ S %s V %s %s %s" % (x, a[0], f, x, v[0], b[0]), g(1), g(2))
    if isfn(t):
        c = [x for x, u in visible(env) if u == t]
        if c and random.random() < .4: x = random.choice(c); return ("V " + x, x, x)
        if random.random() < .3:
            e = call(d, t, env)
            if e: return e
        ps, b = lam(min(d, 3), t, env); return ("P %d %s %s" % (len(ps), " ".join(ps), b[0]),) + tuple("(fun %s -> %s)" % (" ".join(ps), b[i]) for i in (1, 2))
    if d > 1:
        q = random.random()
        if q < .15:
            e = call(d, t, env)
            if e: return e
        elif q < .3:
            u = ftype(); f_ = random.choice("fgh"); ps, b = lam(d-1, u, env); c = gen(d-1, t, [(f_, u)] + env)
            return ("L %s P %d %s %s %s" % (f_, len(ps), " ".join(ps), b[0], c[0]),) + tuple("(let %s %s = %s in %s)" % (f_, " ".join(ps), b[i], c[i]) for i in (1, 2))
        elif q < .4:
            e = rec(d, t, env)
            if e: return e
        elif q < .43:   # a function that is not a name
            u = ("fn", ("int",), t); ps, b = lam(d-1, u, env); a = gen(d-2, "int", env)
            return ("A 1 P 1 %s %s %s" % (ps[0], b[0], a[0]),) + tuple("((fun %s -> %s) (%s))" % (ps[0], b[i], a[i]) for i in (1, 2))
    r = random.random()
    if t == "int":
        if d <= 0 or r < .08:
            if random.random() < .5: x = pick(env, "int"); return ("V " + x, x, x)
            if random.random() < .4: x = random.choice(["ra", "rb"]); return ("G contents V " + x, "!" + x, "!" + x)
            k = const(); return ("I %d" % k, str(k), str(k))
        if r < .45:
            o = random.choice(A); b = gen(d-1, "int", env)
            if o in ("lsl", "lsr"): k = random.randrange(32); b = ("I %d" % k,) + (str(k),) * 2
            a = gen(d-1, "int", env); f = lambda i: "(%s %s %s)" % (a[i], o, b[i]); return ("O %s %s %s" % (o, a[0], b[0]), f(1), f(2))
        if r < .62: return let(d, t, env)
        if r < .74: return ite(d, t, env)
        if r < .84:
            x = random.choice(["ra", "rb"]); v = gen(d-1, "int", env); f = lambda i: "(%s := %s%s)" % (x, v[i], "; 0" if i == 1 else "")
            return ("S contents V %s %s" % (x, v[0]), f(1), f(2))
        if r < .93:
            x = random.choice(["i", "x", "y"]); up = random.random() < .5; lo = gen(d-2, "int", env)
            if random.random() < .8:   # a short one
                k = random.randrange(-1, 4); hi = ("O %s %s I %d" % ("+" if up else "-", lo[0], k),) + tuple("(%s %s (%d))" % (lo[i], "+" if up else "-", k) for i in (1, 2)) if k >= 0 else ("I 2", "2", "2")
                if k < 0: lo = ("I 1", "1", "1") if up else ("I 4", "4", "4")
            else: hi, up, lo = ("I 1073741823",) + ("1073741823",) * 2, True, ("I 1073741822",) + ("1073741822",) * 2
            b = gen(d-1, "int", [(x, "int")] + env)
            f = lambda i: "(for %s = %s %s %s do %s done%s)" % (x, lo[i], "to" if up else "downto", hi[i], "ignore " + b[1] if i == 1 else b[2], "; 0" if i == 1 else "")
            return ("%s %s %s %s %s" % ("U" if up else "D", x, lo[0], hi[0], b[0]), f(1), f(2))
        fresh[0] += 1; c = gen(d-2, "bool", env); b = gen(d-2, "int", env)   # while ra < k && c do b; ra := ra + 1 done
        k = random.randrange(1, 9); bod = lambda i: "%s; ra := !ra + 1" % ("ignore " + b[1] if i == 1 else b[2])
        f = lambda i: "(while !ra < %d && %s do %s%s done%s)" % (k, c[i], "tick (); " if i == 1 else "", bod(i), "; 0" if i == 1 else "")
        return ("W ? O < G contents V ra I %d %s N L _ %s S contents V ra O + G contents V ra I 1" % (k, c[0], b[0]), f(1), f(2))
    if d <= 0 or r < .1:
        if random.random() < .5: x = pick(env, "bool"); return ("V " + x, x, x)
        return ("T", "true", "true") if random.random() < .5 else ("N", "false", "false")
    if r < .6:
        o = random.choice(C); u = "int" if random.random() < .85 else "bool"; a, b = gen(d-1, u, env), gen(d-1, u, env)
        # comp.ml evaluates the left operand of > and >= first; the OCaml text says so
        f = lambda i: "(let l_ = %s in l_ %s %s)" % (a[1], o, b[1]) if i == 1 and o in (">", ">=") else "(%s %s %s)" % (a[i], o, b[i])
        return ("O %s %s %s" % (o, a[0], b[0]), f(1), f(2))
    if r < .72: a, b = gen(d-1, "bool", env), gen(d-1, "bool", env); f = lambda i: "(%s && %s)" % (a[i], b[i]); return ("? %s %s N" % (a[0], b[0]), f(1), f(2))
    if r < .84: a, b = gen(d-1, "bool", env), gen(d-1, "bool", env); f = lambda i: "(%s || %s)" % (a[i], b[i]); return ("? %s T %s" % (a[0], b[0]), f(1), f(2))
    return let(d, t, env) if r < .92 else ite(d, t, env)
def let(d, t, env):
    u = random.choice(["int", "int", "bool", random.choice(DATA)]); x = random.choice(["x", "y", "z", "k0"] if u == "int" else ["p", "q0"] if u == "bool" else ["s", "t", "c"])
    a = gen(d-1, u, env); b = gen(d-1, t, [(x, u)] + env); f = lambda i: "(let %s = %s in %s)" % (x, a[i], b[i]); return ("L %s %s %s" % (x, a[0], b[0]), f(1), f(2))
def ite(d, t, env):
    c, a, b = gen(d-1, "bool", env), gen(d-1, t, env), gen(d-1, t, env); f = lambda i: "(if %s then %s else %s)" % (c[i], a[i], b[i]); return ("? %s %s %s" % (c[0], a[0], b[0]), f(1), f(2))
TYPES = """type t = A | B of int | C of int * bool | D | E of t * int * int list
type s = { mutable u : int; mutable w : bool }
type r = { mutable f0 : int; mutable f1 : bool; mutable f2 : int list; mutable f3 : int; mutable f4 : s; mutable f5 : int }
type v = V0 of int | V1 of bool | V2 of int * int list | V3 of t | V4 of int * int * bool * int * int | V5 of (int * bool) | V6 of s option"""
P, M, R = [], [], ["", "external raise : exn -> 'a = \"%raise\"", 'external sget : string -> int -> char = "%string_safe_get"', 'external seq : string -> string -> bool = "caml_string_equal"', "external aset : 'a array -> int -> 'a -> unit = \"%array_safe_set\"", "external make : int -> 'a -> 'a array = \"caml_make_vect\"", 'external coi : char -> int = "%identity"', 'external cb : int -> bytes = "caml_create_bytes"', 'external blen : bytes -> int = "%string_length"', 'external bget : bytes -> int -> int = "%bytes_unsafe_get"',
    'external bset : bytes -> int -> int -> unit = "%bytes_unsafe_set"', 'external b2s : bytes -> string = "%bytes_to_string"',
    "let cat a b = let n = String.length a in let m = String.length b in let r = cb (n + m) in for i = 0 to n - 1 do bset r i (coi (sget a i)) done; for i = 0 to m - 1 do bset r (n + i) (coi (sget b i)) done; b2s r", *TYPES.split("\n"), "let k0 = 5", "let q0 = true", "let ra = ref 3", "let rb = ref 0"]
for i in range(n):
    t = random.choice(["int", "int", "bool"]); e = gen(random.randrange(1, 9), t, [("k0", "int"), ("q0", "bool")])
    while len(e[2]) > 900 or len(e[1]) > 6000: e = gen(3, t, [("k0", "int"), ("q0", "bool")])
    P.append(" ".join(e[0].split())); M.append("let () = run (fun () -> string_of_%s (%s))" % (t, e[1])); R += ["ra := 3; rb := 0 - 4", e[2], "!ra", "!rb"]
open(out + "/progs.txt", "w").write("\n".join(P) + "\n"); open(out + "/repl.txt", "w").write("\n".join(R) + "\n")
open(out + "/progs.ml", "w").write(TYPES + """
let w x = ((x + 0x40000000) land 0x7FFFFFFF) - 0x40000000   (* 31 bits *)
let ( + ) a b = w (a + b) let ( - ) a b = w (a - b) let ( * ) a b = w (a * b) let ( / ) a b = w (a / b)
let ( lsl ) a b = w (a lsl b) let ( lsr ) a b = w ((a land 0x7FFFFFFF) lsr b)
exception Timeout
let sget s i = Char.code (String.get s i) let seq = String.equal let aset a i v = Array.set a i v; 0
let make n v = if n < 0 || n > 65535 then raise (Invalid_argument "index out of bounds") else Array.make n v    (* OCaml's message is "Array.make" *)
let cb n = if n < 0 || n > 262139 then raise (Invalid_argument "index out of bounds") else Bytes.make n '\\000'     (* OCaml leaves the contents open *)
let blen = Bytes.length let bget b i = Char.code (Bytes.get b i) let bset b i c = Bytes.set b i (Char.unsafe_chr c); 0 let b2s = Bytes.unsafe_to_string
let cat (a : string) b = a ^ b
let k0 = 5 let q0 = true let ra = ref 3 let rb = ref (-4) let ticks = ref 0
let tick () = ticks := Stdlib.( + ) !ticks 1; if !ticks > 100000 then raise Timeout
let run f = ra := 3; rb := -4; ticks := 0;
  print_endline (try let s = f () in Printf.sprintf "%s %d %d" s !ra !rb with Timeout -> "timeout" | e ->
    Printf.sprintf "exception %d %d %d" (match e with Out_of_memory -> 0 | Sys_error _ -> 1 | Failure _ -> 2 | Invalid_argument _ -> 3 | End_of_file -> 4 | Division_by_zero -> 5 | Not_found -> 6 | Match_failure _ -> 7 | Stack_overflow -> 8 | _ -> 9) !ra !rb)
""" + "\n".join(M) + "\n")
