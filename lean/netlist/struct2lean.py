#!/usr/bin/env python3
"""struct2lean.py netlist.sv Out.lean : the netlist of `verilator --struct-only-output`, as Lean definitions.

One flat module, one clock.  Each net becomes a definition over the state; `next` is one clock edge.  Anything not known here is an error:
a netlist this accepts has been translated whole."""
import re, sys
src, out = sys.argv[1], sys.argv[2]
def die(m): sys.exit("struct2lean: " + m)
text = re.sub(r"//[^\n]*", "", open(src).read())
if len(re.findall(r"\bmodule\b", text)) != 1: die("one flat module expected")
head = re.search(r"module\s+(\w+)\s*\((.*?)\);(.*)endmodule", text, re.S)
if not head: die("no module")
name, ports, body = head.groups()
W, inputs, outputs, params = {}, [], [], {}
def width(r): return 1 if not r else int(r[0]) - int(r[1]) + 1
for p in ports.split(","):
    m = re.fullmatch(r"\s*(input|output)\s+logic\s+(?:\[(\d+):0\]\s*)?(\w+)\s*", p) or die("port " + p)
    W[m[3]] = int(m[2] or 0) + 1; (inputs if m[1] == "input" else outputs).append(m[3])
stmts = [s.strip() for s in body.split(";") if s.strip()]
drive, dffs, mems, order = {}, [], [], []
def const(t):
    m = re.fullmatch(r"(\d+)'(s?)([hdb])([0-9a-fA-F_]+)", t)
    if not m: return None
    w = int(m[1]); v = int(m[4].replace("_", ""), {"h": 16, "d": 10, "b": 2}[m[3]])
    if v >> w: die("constant " + t)
    return w, v
def split(s):
    d, cur, res = 0, "", []
    for c in s:
        d += c in "{[("; d -= c in "}])"
        if c == "," and d == 0: res.append(cur.strip()); cur = ""
        else: cur += c
    return res + [cur.strip()]
def ref(n):
    if n not in W: die("net " + n)
    return "(%s s)" % n if n in drive else "s.%s" % n
def expr(t):
    """(width, Lean term, nets read)"""
    t = t.strip(); c = const(t)
    if c: return c[0], "(%d#%d)" % (c[1], c[0]), []
    if t in params: return expr(params[t])
    if re.fullmatch(r"\w+", t): return W.get(t) or die("net " + t), ("REF", t), [t]
    m = re.fullmatch(r"(\w+)\[(\d+)(?:(:|\+:)(\d+))?\]", t)
    if m:
        n = m[1]
        if m[3] is None: lo, w = int(m[2]), 1
        elif m[3] == ":": lo, w = int(m[4]), int(m[2]) - int(m[4]) + 1
        else: lo, w = int(m[2]), int(m[4])
        if n not in W or lo + w > W[n]: die("select " + t)
        return w, ("SEL", n, lo, w), [n]
    m = re.fullmatch(r"\{(\d+)(\{.*\})\}", t, re.S)
    if m and split(t[1:-1]) == [t[1:-1].strip()]:
        w, x, r = expr(m[2][1:-1]); k = int(m[1])
        return k * w, ("REP", k, w, x), r
    if t[0] == "{" and t[-1] == "}":
        ps = [expr(p) for p in split(t[1:-1])]
        return sum(p[0] for p in ps), ("CAT", ps), [r for p in ps for r in p[2]]
    die("expression " + t)
def show(x):
    if isinstance(x, str): return x
    if x[0] == "REF": return ref(x[1])
    if x[0] == "SEL": return "(%s.extractLsb' %d %d)" % (ref(x[1]), x[2], x[3])
    if x[0] == "REP":
        if x[3] == "(0#%d)" % x[2]: return "(0#%d)" % (x[1] * x[2])
        return "(BitVec.replicate %d %s : BitVec %d)" % (x[1], show(x[3]), x[1] * x[2])
    if x[0] == "CAT":
        ps = x[1]; w = sum(p[0] for p in ps); z = lambda p: isinstance(p[1], str) and p[1].startswith("(0#") or p[1][0] == "REP" and p[1][3] == "(0#%d)" % p[1][2]
        if len(ps) == 2 and z(ps[0]): return "(%s.setWidth %d)" % (show(ps[1][1]), w)                       # zero extension
        if len(ps) == 2 and z(ps[1]): return "(%s.setWidth %d <<< %d)" % (show(ps[0][1]), w, ps[1][0])
        if len(ps) == 3 and z(ps[0]) and z(ps[2]): return "(%s.setWidth %d <<< %d)" % (show(ps[1][1]), w, ps[2][0])
        if len(ps) == 2 and ps[0][1][0] == "REP" and isinstance(ps[0][1][3], tuple) and ps[0][1][3][0] == "SEL" and ps[1][1] == ("REF", ps[0][1][3][1]) and ps[0][1][3][2:] == (ps[1][0] - 1, 1):
            return "(%s.signExtend %d)" % (show(ps[1][1]), w)                                                 # the bit repeated is the top one
        w, r = x[1][-1][0], show(x[1][-1][1])
        for p in reversed(x[1][:-1]): w += p[0]; r = "(%s ++ %s : BitVec %d)" % (show(p[1]), r, w)
        return r
BIN = {"adder": "{a} + {b}", "subtractor": "{a} - {b}", "multiplier": "{a} * {b}", "multiplier_signed": "{a} * {b}", "bitwise_and": "{a} &&& {b}",
       "bitwise_or": "{a} ||| {b}", "bitwise_xor": "{a} ^^^ {b}", "shifter_left": "{a} <<< {b}", "shifter_right": "{a} >>> {b}", "shifter_right_arith": "{a}.sshiftRight' {b}"}
CMP = {"comparator_eq": "{a} = {b}", "comparator_neq": "¬ {a} = {b}", "comparator_lt": "{a} < {b}", "comparator_lte": "{a} ≤ {b}", "comparator_gt": "{b} < {a}", "comparator_gte": "{b} ≤ {a}",
       "comparator_lt_signed": "{a}.slt {b} = true", "comparator_lte_signed": "{a}.sle {b} = true", "comparator_gt_signed": "{b}.slt {a} = true", "comparator_gte_signed": "{b}.sle {a} = true"}
cells = {}
def drv(n, w, term, reads):
    if n in drive: die("two drivers of " + n)
    if W.get(n) != w: die("%s is %s bits, driven with %d" % (n, W.get(n), w))
    drive[n] = (term, reads); order.append(n)
for st in stmts:
    m = re.fullmatch(r"logic\s+(?:signed\s+)?(?:\[(\d+):0\]\s*)?(\w+)", st)
    if m: W[m[2]] = int(m[1] or 0) + 1; continue
    m = re.fullmatch(r"localparam\s+(\w+)\s*=\s*(.*)", st, re.S)
    if m: params[m[1]] = m[2]; continue
    if st.startswith("assign"): continue
    m = re.fullmatch(r"(\w+)\s*(?:#\((.*?)\)\)?)?\s+(\w+)\s*\((.*)\)", st, re.S)
    if not m: die("statement " + st[:200])
for st in stmts:
    if st.startswith(("logic ", "localparam ")): continue
    m = re.fullmatch(r"assign\s+(\w+)\s*=\s*(.*)", st, re.S)
    if m: w, x, r = expr(m[2]); drv(m[1], w, x, r); continue
    m = re.match(r"(\w+)\s*(#\()?", st); k = m[1]
    par = dict(re.findall(r"\.([A-Z_0-9]+)\(([^()]*)\)", st)); cells[k] = cells.get(k, 0) + 1
    pins = {a: b.strip() for a, b in re.findall(r"\.([a-z][a-z_0-9]*)\(([^()]*)\)", st)}
    if k == "dff_en":
        if par["IS_ASYNC"] != "0" or pins["clk"] != "clk": die("register " + st)
        dffs.append((pins["q"], par["RESET_VAL"], pins.get("rst", "1'h0"), pins.get("en", "1'h1"), pins["d"], int(par["WIDTH"]))); continue
    if k in ("memory_1w1r_sync", "memory_1w2r_sync"):
        if pins["clk"] != "clk" or set(par) - {"ADDR_WIDTH", "DATA_WIDTH", "HELD1"}: die("memory " + st)
        inst = re.search(r"\)\s*(\w+)_inst\s*\(", st)[1]
        rd = [("re", "raddr", "rdata", 0)] if k == "memory_1w1r_sync" else [("re1", "raddr1", "rdata1", int(par.get("HELD1", "0"))), ("re2", "raddr2", "rdata2", 0)]
        mems.append((inst, int(par["ADDR_WIDTH"]), int(par["DATA_WIDTH"]), pins, rd)); continue
    w = int(par.get("WIDTH", "1"))
    def pin(n, want):
        e = expr(pins[n]); 
        if e[0] != want: die("%s.%s is %d bits, not %d" % (st[:60], n, e[0], want))
        return e
    if k == "mux2":
        s, a, b = pin("sel", 1), pin("in0", w), pin("in1", w); drv(pins["out"], w, ("MUX", s[1], a[1], b[1]), s[2] + b[2] + a[2])
    elif k in BIN:
        a = pin("a", w); b = expr(pins["b"]) if k.startswith("shifter") else pin("b", w)      # a shift amount has its own width
        drv(pins["out"], w, ("OP", BIN[k], a[1], b[1]), a[2] + b[2])
    elif k in CMP: a, b = pin("a", w), pin("b", w); drv(pins["out"], 1, ("CMP", CMP[k], a[1], b[1]), a[2] + b[2])
    elif k == "bitwise_not": a = pin("in", w); drv(pins["out"], w, ("OP", "~~~{a}", a[1], ""), a[2])
    elif k == "negator": a = pin("in", w); drv(pins["out"], w, ("OP", "-{a}", a[1], ""), a[2])
    elif k == "logical_not":
        a = expr(pins["in"]); drv(pins["out"], 1, ("CMP", "{a} = 0#%d" % a[0], a[1], ""), a[2])
    else: die("cell " + k)
def term(x):
    if x[0] == "MUX": return "if %s = 1#1 then %s else %s" % (show(x[1]), show(x[3]), show(x[2]))
    if x[0] == "OP": return x[1].format(a=show(x[2]), b=show(x[3]))
    if x[0] == "CMP": return "BitVec.ofBool (decide (%s))" % x[1].format(a=show(x[2]), b=show(x[3]))
    return show(x)
def show2(x): return term(x) if isinstance(x, tuple) and x[0] in ("MUX", "OP", "CMP") else show(x)
regs = [(d[0], d[5]) for d in dffs] + [(m[3][p[2]], m[2]) for m in mems for p in m[4]]
for n, w in regs:
    if n in drive or not re.fullmatch(r"\w+", n) or W[n] != w: die("register " + n)
state = dict(regs); 
if len(state) != len(regs): die("two registers of one name")
# combinational order
topo, mark = [], {}
sys.setrecursionlimit(100000)
def visit(n):
    if n not in drive: 
        if n not in state and n not in inputs: die("undriven " + n)
        return
    if mark.get(n) == 2: return
    if mark.get(n) == 1: die("loop through " + n)
    mark[n] = 1
    for r in drive[n][1]: visit(r)
    mark[n] = 2; topo.append(n)
for n in order: visit(n)
with open(out, "w") as f:
    p = lambda s="": f.write(s + "\n")
    p("import NetPre\n/- Made by struct2lean.py from the netlist of `verilator --struct-only-output`.  Do not edit. -/\nset_option linter.all false\nset_option maxRecDepth 100000\nnamespace Net\n")
    p("/-- The registers, the memories' output registers, the memories, and the inputs. -/\nstructure S where")
    for n, w in regs: p("  %s : BitVec %d" % (n, w))
    for m in mems: p("  %s : BitVec %d → BitVec %d" % (m[0], m[1], m[2]))
    for n in inputs:
        if n != "clk": p("  %s : BitVec %d" % (n, W[n]))
    p()
    for n in topo: p("@[net] def %s (s : S) : BitVec %d := %s" % (n, W[n], show2(drive[n][0])))
    p()
    for q, rv, rst, en, d, w in dffs:
        dd = expr(d)
        if dd[0] != w: die("register %s is %d bits, driven with %d" % (q, w, dd[0]))
        v = const(rv)[1] if const(rv) else int(rv); assert not v >> w; core = show(dd[1]); e = expr(en)
        if e[1] != "(1#1)": core = "if %s = 1#1 then %s else s.%s" % (show(e[1]), core, q)
        r = expr(rst)
        if r[1] != "(0#1)": core = "if %s = 1#1 then %s else %s" % (show(r[1]), "(%d#%d)" % (v, w), core)
        p("@[net] def next_%s (s : S) : BitVec %d := %s" % (q, w, core))
    for inst, aw, dw, pins, rd in mems:
        g = lambda n: show(expr(pins[n])[1])
        for re_, ra, q, held in rd:
            other = "s.%s" % pins[q]
            if held: other = "if %s = 1#1 then s.%s %s else %s" % (g("we"), inst, g("waddr"), other)   # the port is the write's: it loads the word before the write
            p("@[net] def next_%s (s : S) : BitVec %d := if %s = 1#1 then s.%s %s else %s" % (pins[q], dw, g(re_), inst, g(ra), other))
        p("@[net] def next_%s (s : S) : BitVec %d → BitVec %d := if %s = 1#1 then (fun a => if a = %s then %s else s.%s a) else s.%s" % (inst, aw, dw, g("we"), g("waddr"), g("wdata"), inst, inst))
    p("\n/-- One clock edge; the inputs of the next cycle are `i`'s. -/\ndef next (s i : S) : S where")
    for n, _ in regs: p("  %s := next_%s s" % (n, n))
    for m in mems: p("  %s := next_%s s" % (m[0], m[0]))
    for n in inputs:
        if n != "clk": p("  %s := i.%s" % (n, n))
    p("\nend Net")
print("%d nets, %d registers of %d bits, %d memories; cells: %s" % (len(topo), len(dffs), sum(d[5] for d in dffs), len(mems), " ".join("%s:%d" % c for c in sorted(cells.items()))))
