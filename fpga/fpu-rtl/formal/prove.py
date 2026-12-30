#!/usr/bin/env python3
"""The FPU against IEEE 754 binary64 as SMT-LIB defines it, for every input.

    python3 prove.py            everything (about an hour on two cores: nearly all of it is addition)
    python3 prove.py mul conv   some groups: conv cmp add sub mul (the pieces); whole div sqrt (with the state machine; DivSqrt.lean has the rest of div and sqrt)
    -j N                        how many at a time

Needs yosys (or pip's yowasp-yosys) and pip's bitwuzla.  README.md says what is trusted."""
import os, re, shutil, subprocess, sys, time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__)); RTL = os.path.dirname(HERE); OUT = os.path.join(HERE, "build")
LIMIT = 3600    # seconds for one question


def once(s, a, b):
    if s.count(a) != 1: sys.exit("prove.py: expected once in the RTL, found %d times: %s" % (s.count(a), a[:70]))
    return s.replace(a, b)


def yosys(y, script):
    r = subprocess.run([y, "-q", "-p", script], capture_output=True, text=True)
    if r.returncode: sys.exit("prove.py: yosys: " + (r.stdout + r.stderr)[-2000:])


def models():
    """The questions' circuits as SMT-LIB."""
    os.makedirs(OUT, exist_ok=True)
    f = open(RTL + "/fpu_hardfloat.v").read()
    # the conversions are not a module of their own in the wrapper: the same lines, made one
    i, j = f.index("\twire signed [31:0] int_in"), f.index("\t// ---- fused multiply-add: add")
    open(OUT + "/convert.v", "w").write("module convert (input [63:0] a_r, output [63:0] o_of, output [31:0] o_to);\n" + f[i:j] + "\tassign o_of = of_int;\n\tassign o_to = to_int;\nendmodule\n")
    h = open(RTL + "/hardfloat.v").read()
    m = h[h.index("module MulAddRecFNPipe_1("):]; m = m[:m.index("\nendmodule") + 11]
    m = once(m, "module MulAddRecFNPipe_1(", "module MulAddCut(\n  input [105:0] cut_prod, output [52:0] cut_a, output [52:0] cut_b,")
    m = once(m, "wire [105:0] _mulAddResult_T = mulAddRecFNToRaw_preMul_io_mulAddA * mulAddRecFNToRaw_preMul_io_mulAddB;",
             "wire [105:0] _mulAddResult_T = cut_prod; assign cut_a = mulAddRecFNToRaw_preMul_io_mulAddA; assign cut_b = mulAddRecFNToRaw_preMul_io_mulAddB;")
    open(OUT + "/cut.v", "w").write(m)
    y = shutil.which("yosys") or shutil.which("yowasp-yosys") or sys.exit("prove.py: no yosys")
    os.chdir(HERE)
    for t in ["trip", "compare", "convert", "addsub", "multiply"]:
        s = "read_verilog harness.v build/convert.v build/cut.v ../recode64.v ../hardfloat.v; hierarchy -top %s; proc; flatten; opt -nodffe -nosdff; opt -full -nodffe -nosdff; " % t
        s += "select -assert-none t:$dffe t:$sdff t:$adff t:$sdffe t:$adffe; techmap -map nodff.v; opt -full; opt_clean; check -assert; select -assert-none t:$dff; write_smt2 build/%s.smt2" % t
        yosys(y, s)
    s = "read_verilog whole.v harness.v ../fpu_hardfloat.v ../recode64.v ../hardfloat.v build/cut.v; hierarchy -top whole; proc; flatten fma_add fma_mul; techmap -map nodff.v fma_add fma_mul; "
    s += "select -assert-none fma_add/t:$dff fma_mul/t:$dff; select fma_add fma_mul; " + "opt_expr; opt_clean; " * 4 + "select -clear; flatten; opt_clean; check -assert; write_smt2 -wires build/whole.smt2"
    yosys(y, s)


def ask(job):
    """-> (name, answer, seconds).  A question about n clocks has the states s, s1, ... sn, each following from the one before, with resetn high"""
    name, top, asserts, _, n, reset, cut = job
    p = "%s/q_%s.smt2" % (OUT, name); m = open("%s/%s.smt2" % (OUT, top)).read()
    if cut: m = "(declare-fun product ((_ BitVec 106) (_ BitVec 106)) (_ BitVec 106))\n" + m.replace("(bvmul ", "(product ")      # any function will do
    st = ["s"] + ["s%d" % i for i in range(1, n + 1)]
    q = "".join("(declare-const %s |%s_s|)\n" % (x, top) for x in st) + "".join("(assert (|%s_t| %s %s))\n" % (top, x, y) for x, y in zip(st, st[1:]))
    q += "".join("(assert %s)\n" % ("(|%s_n resetn| %s)" % (top, x) if reset else "(not (|%s_n resetn| %s))" % (top, x)) for x in st[:-1]) + "".join("(assert %s)\n" % a for a in asserts)
    open(p, "w").write("(set-logic ALL)\n" + m + q + "(check-sat)\n")
    t = time.time()
    code = "import bitwuzla,sys\no=bitwuzla.Options(); o.set(bitwuzla.Option.TIME_LIMIT_PER,%d)\nbitwuzla.Parser(bitwuzla.TermManager(),o).parse(sys.argv[1])" % (LIMIT * 1000)
    r = subprocess.run([sys.executable, "-c", code, p], capture_output=True, text=True)
    return name, (r.stdout + r.stderr).strip()[-300:], time.time() - t


# ---- the questions.  Each asks for a counter-example, so "unsat" is a proof
def net(top, n): return "(|%s_n %s| s)" % (top, n)
def fp(x): return "((_ to_fp 11 53) %s)" % x
def bits(x, h, l): return "((_ extract %d %d) %s)" % (h, l, x)
def bv(v, n): return "(_ bv%d %d)" % (v, n)
def no(x): return "(not %s)" % x
def ex(x): return bits(x, 62, 52)
def land(*x): return "(and true %s)" % " ".join(x)
def zx(x, n): return "((_ zero_extend %d) %s)" % (n, x)
finite = "(and (not (fp.isNaN {0})) (not (fp.isInfinite {0})) (not (fp.isZero {0})))"      # and not zero


def machine(q):
    """fpu_hardfloat itself, clock by clock."""
    D = "fpu.divsqrt.divSqrtRecFNToRaw.divSqrtRawFN_."
    def w(n, i=0): return "(|whole_n %s| s%s)" % (n, i or "")
    def eq(x, v, n): return "(= %s %s)" % (x, bv(v, n))
    def b1(x): return "(= %s #b1)" % x
    quiet = lambda i: land(no(w("fpu.div_valid", i)), no(w("fpu.fma_valid", i)), no(w("fpu.fma.valid_stage0_v", i)), no(w("fpu.fma.io_validout_v", i)))
    # ready for `start`, and nothing left over from the operation before
    ready = lambda i: land(eq(w("fpu.state", i), 0, 3), quiet(i), w(D + "inReady", i), no(w(D + "rawOutValid", i)), eq(w(D + "cycleNum", i), 0, 6))
    a, b = w("a"), w("b"); fa, fb = fp(a), fp(b); res = lambda n: fp(w("result", n))
    begin = lambda op: [ready(0), w("start"), eq(w("op"), op, 4)]
    # done is low for n-1 clocks, then high with the answer, and the machine is ready again
    ends = lambda n, answer: no(land(*[no(w("done", i)) for i in range(1, n)], w("done", n), ready(n), answer))
    same = lambda n: "(= %s %s)" % (w(n, 0), w(n, 1))
    q("whole", "reset", "whole", no(land(ready(1), no(w("done", 1)))), n=1, reset=False)
    q("whole", "waits", "whole", ready(0), no(w("start")), no(land(ready(1), no(w("done", 1)), same("result"), same("flag"))), n=1)
    q("whole", "can_start", "whole", *begin(3), want="sat", n=3)
    for op, name, f in (5, "lt", "fp.lt"), (6, "le", "fp.leq"), (7, "eq", "fp.eq"): q("whole", name, "whole", *begin(op), ends(3, "(= %s (%s %s %s))" % (w("flag", 3), f, fa, fb)), n=3)
    for op, name, f in (8, "neg", "fp.neg"), (9, "abs", "fp.abs"): q("whole", name, "whole", *begin(op), ends(3, "(= %s (%s %s))" % (res(3), f, fa)), n=3)
    lo = bits(a, 31, 0); in_range = "(fp.lt (fp.abs %s) ((_ to_fp 11 53) RNE 2147483648.0))" % fa
    q("whole", "of_int", "whole", *begin(10), ends(3, "(= %s ((_ to_fp 11 53) RNE %s))" % (res(3), lo)), n=3)
    q("whole", "to_int", "whole", *begin(11), ends(3, "(= %s (ite %s ((_ fp.to_sbv 32) RTZ %s) %s))" % (bits(w("result", 3), 31, 0), in_range, fa, bv(0, 32))), n=3)
    # add, sub, mul: what fma_add and fma_mul of harness.v answer, which the groups add, sub and mul are about
    one = eq(w("one"), 2048 << 52, 65)
    for op, name, o in (0, "add", "sum"), (1, "sub", "dif"), (2, "mul", "prd"): q("whole", name, "whole", *begin(op), one, ends(7, "(= %s %s)" % (w("result", 7), w(o))), n=7, cut=op == 2)

    # Division and square root.  X, R and c are the divider's registers, A and B the significands 1.f * 2^52, E the recoded exponents
    rec = lambda x, i=0: w("fpu.%s_rec" % x, i); E = lambda x, i=0: bits(rec(x, i), 63, 52); sign = lambda x, i: b1(bits(rec(x, i), 64, 64))
    M = lambda x, i=0: "(concat #b1 %s)" % bits(rec(x, i), 51, 0)
    c = lambda i: w(D + "cycleNum", i); X = lambda i: w(D + "sigX_Z", i); R = lambda i: w(D + "rem_Z", i); nz = lambda i: w(D + "notZeroRem_Z", i); fractB = lambda i: w(D + "fractB_Z", i)
    x64 = lambda i: zx(X(i), 9); r64 = lambda i: zx(R(i), 9); shl = lambda v, k: "(bvshl %s %s)" % (v, bv(k, 64)); P = lambda k: bv(1 << k, 64)
    pw = lambda i, k: "(bvshl %s ((_ zero_extend 58) (bvsub %s %s)))" % (P(0), c(i), bv(k, 6))         # 2^(c-k)
    normal = lambda x, i: land("(bvuge %s %s)" % (E(x, i), bv(974, 12)), "(bvule %s %s)" % (E(x, i), bv(3071, 12)))
    B2 = lambda i: zx("(concat %s #b0)" % M("b", i), 10); A2 = lambda i: zx("(concat %s #b0)" % M("a", i), 10)
    # in the middle of it: true from the last clock of *_enter to the first of *_finish
    def busy(i, sq):
        return land(eq(w("fpu.state", i), 3, 3), quiet(i), no(w("done", i)), eq(w("fpu.op_r", i), 4 if sq else 3, 4), "(= %s %s)" % (w(D + "sqrtOp_Z", i), "true" if sq else "false"),
            *[no(w(D + n, i)) for n in ("isNaN_Z", "isInf_Z", "isZero_Z", "majorExc_Z")], eq(w(D + "roundingMode_Z", i), 0, 3),
            "(= %s %s)" % (w(D + "inReady", i), w(D + "rawOutValid", i)), "(= %s %s)" % (w(D + "inReady", i), eq(c(i), 1, 6)), "(bvuge %s %s)" % (c(i), bv(1, 6)), "(bvule %s %s)" % (c(i), bv(55, 6)),
            normal("a", i), "true" if sq else normal("b", i), "(= %s %s)" % (w(D + "sign_Z", i), "false" if sq else "(xor %s %s)" % (sign("a", i), sign("b", i))),
            "(= %s %s)" % (w(D + "sExp_Z", i), w(D + ("_sExp_Z_T_1" if sq else "sSatExpQuot_S_div"), i)),
            eq("(bvand %s (bvsub %s %s))" % (x64(i), pw(i, 1), P(0)), 0, 64), "(= %s (not %s))" % (nz(i), eq(R(i), 0, 55)))
    dividing = lambda i: land(busy(i, 0), "(bvult %s %s)" % (r64(i), B2(i)), "(= %s (concat %s #b0))" % (fractB(i), bits(rec("b", i), 51, 0)))
    rooting = lambda i: land(busy(i, 1), "(=> (bvuge %s %s) (= %s %s))" % (c(i), bv(2, 6), zx(fractB(i), 11), pw(i, 2)), eq(bits(X(i), 54, 54), 0, 1), "(bvult %s (bvadd %s %s))" % (r64(i), shl(x64(i), 1), pw(i, 1)))
    quiet_till = lambda n: [no(w("done", i)) for i in range(1, n)]; latched = lambda x: "(= %s %s)" % (rec(x, 4), w("fpu.%s_rec_c" % x, 1))
    # zeros, infinities, NaNs, and roots of negative numbers
    q("div", "special", "whole", *begin(3), no(land(finite.format(fa), finite.format(fb))), ends(6, "(= %s (fp.div RNE %s %s))" % (res(6), fa, fb)), n=6)
    q("sqrt", "special", "whole", *begin(4), no(land(finite.format(fa), "(not (fp.isNegative %s))" % fa)), ends(6, "(= %s (fp.sqrt RNE %s))" % (res(6), fa)), n=6)
    # the others: after four clocks, the state is divEnter A B of DivSqrt.lean ...
    new = "(bvuge %s %s)" % (M("a", 4), M("b", 4))
    q("div", "enter", "whole", *begin(3), finite.format(fa), finite.format(fb), no(land(dividing(4), eq(c(4), 55, 6), "(= %s (ite %s %s %s))" % (x64(4), new, P(54), bv(0, 64)),
        "(= %s (ite %s (bvsub %s %s) %s))" % (r64(4), new, A2(4), B2(4), A2(4)), latched("a"), latched("b"), *quiet_till(4))), n=4)
    # ... each clock is divStep B, until the counter is 1 ...
    r2 = shl(r64(0), 1); new = "(bvuge %s %s)" % (r2, B2(0)); more = "(bvuge %s %s)" % (c(0), bv(2, 6))
    q("div", "step", "whole", dividing(0), more, no(land(dividing(1), "(= %s (ite (and %s %s) %s (bvsub %s %s)))" % (c(1), eq(c(0), 3, 6), b1(bits(X(0), 54, 54)), bv(1, 6), c(0), bv(1, 6)),
        "(= %s (ite %s (bvsub %s %s) %s))" % (r64(1), new, r2, B2(0), r2), "(= %s (ite %s (bvadd %s %s) %s))" % (x64(1), new, x64(0), pw(0, 2), x64(0)), same("fpu.a_rec"), same("fpu.b_rec"))), n=1)
    # ... and then the answer comes two clocks later: X/2^54 * 2^(Ea-Eb), with a last bit for the remainder, rounded once
    top = bits(X(0), 54, 54); last = "(ite %s #b1 #b0)" % nz(0)
    exact = "(fp (ite (xor %s %s) #b1 #b0) (bvadd %s (bvsub %s %s) %s) (concat (ite %s (concat %s %s) (concat %s %s #b0)) %s))" % (sign("a", 0), sign("b", 0), bv(16383 - 1, 15), zx(E("a"), 3), zx(E("b"), 3), zx(top, 14),
        b1(top), bits(X(0), 53, 0), last, bits(X(0), 52, 0), last, bv(0, 57))
    finish = lambda e: [eq(c(0), 1, 6), "(bvuge %s %s)" % (X(0), bv(1 << 53, 55)), no(land(no(w("done", 1)), w("done", 2), ready(2), "(= %s ((_ to_fp 11 53) RNE %s))" % (res(2), e)))]
    q("div", "finish", "whole", dividing(0), *finish(exact), n=2)
    # (states like that there are)
    for g, i in ("div", dividing), ("sqrt", rooting):
        q(g, "can_step", "whole", i(0), more, i(1), want="sat", n=1)
        q(g, "can_finish", "whole", i(0), eq(c(0), 1, 6), "(bvuge %s %s)" % (X(0), bv(1 << 53, 55)), w("done", 2), want="sat", n=2)
    # square root: sqrtEnter A odd, where odd says whether Ea is; sqrtStep; and X/2^53 * 2^(Ea/2 - 1024)
    A = zx(M("a", 4), 11); odd = b1(bits(rec("a", 4), 52, 52)); new = "(bvuge %s %s)" % (shl(A, 3), bv(9 << 52, 64))
    q("sqrt", "enter", "whole", *begin(4), finite.format(fa), "(not (fp.isNegative %s))" % fa, no(land(rooting(4), "(= %s (ite %s %s %s))" % (c(4), odd, bv(53, 6), bv(54, 6)),
        "(= %s (ite (and %s %s) %s %s))" % (x64(4), odd, new, bv(3 << 52, 64), P(53)),
        "(= %s (ite %s (bvsub %s (ite %s %s %s)) (bvsub %s %s)))" % (r64(4), odd, shl(A, 3), new, bv(9 << 52, 64), P(54), shl(A, 1), P(53)), latched("a"), *quiet_till(4))), n=4)
    t = "(bvadd %s %s)" % (shl(x64(0), 1), pw(0, 2)); new = "(bvuge %s %s)" % (r2, t)
    q("sqrt", "step", "whole", rooting(0), more, no(land(rooting(1), "(= %s (bvsub %s %s))" % (c(1), c(0), bv(1, 6)), "(= %s (ite %s (bvsub %s %s) %s))" % (r64(1), new, r2, t, r2),
        "(= %s (ite %s (bvadd %s %s) %s))" % (x64(1), new, x64(0), pw(0, 2), x64(0)), same("fpu.a_rec"))), n=1)
    q("sqrt", "finish", "whole", rooting(0), *finish("(fp #b0 (bvadd %s %s) (concat %s %s %s))" % (bv(16383 - 1024, 15), zx(bits(E("a"), 11, 1), 4), bits(X(0), 52, 0), last, bv(0, 58))), n=2)


def questions():
    Q = []
    def q(group, name, top, *asserts, want="unsat", n=0, reset=True, cut=False): Q.append((group, (group + "_" + name, top, asserts, want, n, reset, cut)))
    # recoding
    a, back, rec = net("trip", "a"), net("trip", "back"), net("trip", "rec")
    q("conv", "round_trip", "trip", no("(ite (fp.isNaN %s) (fp.isNaN %s) (= %s %s))" % (fp(a), fp(back), a, back)))
    q("conv", "a_nan_changes", "trip", no("(= %s %s)" % (a, back)), want="sat")     # that the questions are not empty: a signalling NaN comes back quiet
    # a finite number that is not zero: recoded as sign, E, f it is 1.f * 2^(E-2048), and E is between 974 and 3071
    wide = "(fp %s (bvadd ((_ zero_extend 3) %s) %s) (concat %s %s))" % (bits(rec, 64, 64), bits(rec, 63, 52), bv(16383 - 2048, 15), bits(rec, 51, 0), bv(0, 60))
    q("mul", "recoded_value", "trip", finite.format(fp(a)), no("(and (fp.eq %s ((_ to_fp 15 113) RNE %s)) (bvuge %s %s) (bvule %s %s))" % (wide, fp(a), bits(rec, 63, 52), bv(974, 12), bits(rec, 63, 52), bv(3071, 12))))
    # integers: exact one way, and toward zero the other; what does not fit is 0
    c, of, to = net("convert", "a_r"), net("convert", "o_of"), net("convert", "o_to"); lo = bits(c, 31, 0)
    big = "((_ to_fp 11 53) RNE 2147483648.0)"
    q("conv", "of_int", "convert", "(= %s ((_ sign_extend 32) %s))" % (c, lo), no("(= %s ((_ to_fp 11 53) RNE %s))" % (fp(of), lo)))
    q("conv", "to_int", "convert", "(fp.lt (fp.abs %s) %s)" % (fp(c), big), no("(= %s ((_ fp.to_sbv 32) RTZ %s))" % (to, fp(c))))
    q("conv", "to_int_big", "convert", no("(fp.lt (fp.abs %s) %s)" % (fp(c), big)), no("(= %s %s)" % (to, bv(0, 32))))
    q("conv", "neg", "trip", no("(= %s (fp.neg %s))" % (fp("(concat (bvnot %s) %s)" % (bits(a, 63, 63), bits(a, 62, 0))), fp(a))))
    q("conv", "abs", "trip", no("(= %s (fp.abs %s))" % (fp("(concat #b0 %s)" % bits(a, 62, 0)), fp(a))))
    # comparisons
    a, b, lt, eq = [net("compare", n) for n in ("a", "b", "lt", "eq")]
    q("cmp", "lt", "compare", no("(= %s (fp.lt %s %s))" % (lt, fp(a), fp(b)))); q("cmp", "eq", "compare", no("(= %s (fp.eq %s %s))" % (eq, fp(a), fp(b))))
    q("cmp", "le", "compare", no("(= (or %s %s) (fp.leq %s %s))" % (lt, eq, fp(a), fp(b))))
    # subtraction is addition of -b
    q("sub", "is_add_neg", "addsub", no(net("addsub", "same")))
    # addition, by how far apart the exponents are; every pair is in one of these
    a, b = net("addsub", "a"), net("addsub", "b"); goal = no("(= %s (fp.add RNE %s %s))" % (fp(net("addsub", "sum")), fp(a), fp(b)))
    for n, x, y in ("ge", a, b), ("lt", b, a):
        order = "(bvuge %s %s)" % (ex(a), ex(b)) if n == "ge" else "(bvult %s %s)" % (ex(a), ex(b)); d = "(bvsub %s %s)" % (ex(x), ex(y))
        q("add", n + "_far", "addsub", order, "(bvuge %s %s)" % (d, bv(56, 11)), goal)
        for k in range(1, 56): q("add", "%s_%d" % (n, k), "addsub", order, "(= %s %s)" % (d, bv(k, 11)), goal)
    # the same exponent; if the signs differ, by where the difference's first bit is
    level = "(= %s %s)" % (ex(a), ex(b)); fa, fb = bits(a, 51, 0), bits(b, 51, 0); opp = "(distinct %s %s)" % (bits(a, 63, 63), bits(b, 63, 63)); subn = "(= %s %s)" % (ex(a), bv(0, 11))
    for n, e in ("sub", subn), ("nrm", no(subn)):
        q("add", "0_same_" + n, "addsub", level, e, no(opp), goal)
        for o, x, y in ("gt", fa, fb), ("lt", fb, fa):
            for k in range(52):
                r = "(bvsub %s %s)" % (x, y)
                q("add", "0_%s_%s_%d" % (o, n, k), "addsub", level, e, opp, "(bvugt %s %s)" % (x, y), "(= %s #b1)" % bits(r, k, k), "true" if k == 51 else "(= %s %s)" % (bits(r, 51, k + 1), bv(0, 51 - k)), goal)
    q("add", "0_cancel", "addsub", level, opp, "(= %s %s)" % (fa, fb), goal)
    # multiplication: zeros, infinities and NaNs as they are ...
    a, b, x, y, p, out = [net("multiply", n) for n in ("a", "b", "x", "y", "prod", "out")]
    special = no("(and %s %s)" % (finite.format(fp(a)), finite.format(fp(b)))); sig = lambda r: "(concat #b1 %s)" % bits(r, 51, 0)
    zero = lambda r: "(=> (fp.isZero %s) (= %s %s))" % (fp(net("multiply", r)), net("multiply", "sig_" + r), bv(0, 53))
    q("mul", "zero_significand", "multiply", no("(and %s %s)" % (zero("a"), zero("b"))))
    # (a zero's significand is 0, so the product is; for infinities and NaNs the product may be anything)
    q("mul", "special", "multiply", special, "(=> (or (fp.isZero %s) (fp.isZero %s)) (= %s %s))" % (fp(a), fp(b), p, bv(0, 106)), no("(= %s (fp.mul RNE %s %s))" % (fp(out), fp(a), fp(b))))
    # ... and for two others: the core multiplies 1.f by 1.f; and whatever number of that size the product is,
    # what comes out is prod * 2^(Ea + Eb - 2*2048 - 104), rounded once: to nearest, ties to even.  binary128 holds that number exactly
    ok = [finite.format(fp(a)), finite.format(fp(b))]
    q("mul", "significands", "multiply", *ok, no("(and (= %s %s) (= %s %s))" % (net("multiply", "sig_a"), sig(x), net("multiply", "sig_b"), sig(y))))
    top = bits(p, 105, 105); e = "(bvadd ((_ zero_extend 3) %s) ((_ zero_extend 3) %s) ((_ zero_extend 14) %s) %s)" % (bits(x, 63, 52), bits(y, 63, 52), top, bv(16383 - 4096, 15))
    exact = "(fp (bvxor %s %s) %s (ite (= %s #b1) (concat %s #b0000000) (concat %s #b00000000)))" % (bits(a, 63, 63), bits(b, 63, 63), e, top, bits(p, 104, 0), bits(p, 103, 0))
    q("mul", "rounded", "multiply", *ok, "(bvuge %s %s)" % (p, bv(1 << 104, 106)), no("(= %s ((_ to_fp 11 53) RNE %s))" % (fp(out), exact)))
    machine(q)
    return Q


if __name__ == "__main__":
    av = sys.argv[1:]; n = os.cpu_count() or 1
    if "-j" in av: i = av.index("-j"); n = int(av[i + 1]); del av[i:i + 2]
    Q = [q for q in questions() if not av or q[0] in av]
    if not Q: sys.exit(__doc__)
    models(); bad = 0; done = {}
    with Pool(n) as pool:
        for (name, ans, t), want in ((r, {q[1][0]: q[1][3] for q in Q}[r[0]]) for r in pool.imap_unordered(ask, [q[1] for q in Q])):
            g = name.split("_")[0]; c = done.setdefault(g, [0, 0, 0.0]); c[2] += t
            if ans == want: c[0] += 1
            else: c[1] += 1; bad += 1; print("NOT PROVED %s: %s after %.0fs" % (name, ans or "no answer", t), flush=True)
            if t > 60 or g != "add": print("  %-24s %s %.1fs" % (name, ans, t), flush=True)
    for g in done: print("%-5s %d questions answered as they should be, %d not, %.0f s" % (g, *done[g]))
    print("all proved" if not bad else "%d NOT PROVED" % bad); sys.exit(bad != 0)
