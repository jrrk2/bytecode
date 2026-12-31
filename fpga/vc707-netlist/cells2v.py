#!/usr/bin/env python3
"""cells2v.py mapped.json out.v memdir [top] : the mapped netlist (7-series cells) as flat Verilog for simulation, one net a bit.
The cells' meaning is written out here from Xilinx's user guides (UG473, UG474, UG479), for the settings this flow uses; any other setting is an error."""
import json, sys, os
M = json.load(open(sys.argv[1]))['modules']; top = sys.argv[4] if len(sys.argv) > 4 else 'vc707_vm_top'; m = M[top]; out = open(sys.argv[2], 'w'); mem = sys.argv[3]; os.makedirs(mem, exist_ok=True)
def b(x): return "1'b" + (x if x in '01' else '0') if isinstance(x, str) else f'n{x}'
def cat(bits): return '{' + ','.join(b(x) for x in reversed(bits)) + '}'
def num(v): return int(v, 2)
def bits(v, w): return v.replace('x', '0').rjust(w, '0')
L = []; nets = set()
for n, c in m['cells'].items():
    t, k, p = c['type'], c['connections'], c.get('parameters', {})
    for q in k.values(): nets.update(x for x in q if not isinstance(x, str))
    o = lambda q: b(k[q][0])
    i = len(L)
    if t.startswith('LUT'):
        w = int(t[3]); L.append(f"wire [{2**w-1}:0] t{i} = {2**w}'b{bits(p['INIT'], 2**w)}; assign {o('O')} = t{i}[{cat([k[f'I{j}'][0] for j in range(w)])}];")
    elif t in ('MUXF7', 'MUXF8'): L.append(f"assign {o('O')} = {o('S')} ? {o('I1')} : {o('I0')};")
    elif t == 'CARRY4':
        ci = k['CI'][0]; assert k['CYINIT'][0] in ('0', '1') and (k['CYINIT'][0] == '0' or ci == '0')
        prev = '1\'b1' if k['CYINIT'][0] == '1' else b(ci); s = ''
        for j in range(4):
            s += f"wire c{i}_{j} = {b(k['S'][j])} ? {prev} : {b(k['DI'][j])}; assign {b(k['O'][j])} = {b(k['S'][j])} ^ {prev}; assign {b(k['CO'][j])} = c{i}_{j}; "; prev = f'c{i}_{j}'
        L.append(s)
    elif t in ('FDRE', 'FDSE', 'FDRE_1', 'FDCE', 'FDPE'):
        r = {'FDRE': 'R', 'FDRE_1': 'R', 'FDSE': 'S', 'FDCE': 'CLR', 'FDPE': 'PRE'}[t]; v = int(r in ('S', 'PRE')); assert not [x for x in p if x != 'INIT' and num(p[x])]
        edge = ('negedge ' if t == 'FDRE_1' else 'posedge ') + o('C') + (f' or posedge {o(r)}' if t in ('FDCE', 'FDPE') else '')
        L.append(f"reg r{i} = 1'b{p['INIT'][-1] if 'INIT' in p else v}; assign {o('Q')} = r{i}; always @({edge}) if ({o(r)}) r{i} <= 1'b{v}; else if ({o('CE')}) r{i} <= {o('D')};")
    elif t == 'RAM64X1D':
        L.append(f"reg [63:0] t{i} = 64'b{bits(p.get('INIT', '0'), 64)}; assign {o('SPO')} = t{i}[{cat([k[f'A{j}'][0] for j in range(6)])}]; assign {o('DPO')} = t{i}[{cat([k[f'DPRA{j}'][0] for j in range(6)])}];\n"
                 f"always @(posedge {o('WCLK')}) if ({o('WE')}) t{i}[{cat([k[f'A{j}'][0] for j in range(6)])}] <= {o('D')};")
    elif t == 'RAM256X1S':
        assert k['WE'][0] == '0'; L.append(f"wire [255:0] t{i} = 256'b{bits(p['INIT'], 256)}; assign {o('O')} = t{i}[{cat(k['A'])}];")
    elif t == 'RAMB36E1':       # true dual port, both sides of one width, no output register
        const0 = lambda q: all(x == '0' for x in k.get(q, []))
        assert p['RAM_MODE'] == 'TDP' and all(num(p[x]) == 0 for x in ('DOA_REG', 'DOB_REG')) and const0('RSTRAMARSTRAM') and const0('RSTRAMB')
        assert not [x for x in p if x.startswith('IS_') and num(p[x]) and x != 'IS_CLKARDCLK_INVERTED']
        w = num(p['READ_WIDTH_A']); assert w in (1, 2, 4, 9, 18, 36) and num(p['READ_WIDTH_B']) == w
        pw = w // 9; dw = w - pw; lo = dw.bit_length() - 1; aw = 15 - lo      # parity bits, data bits, address bits below and in the word's address
        d = ''.join(bits(p.get(f'INIT_{j:02X}', '0'), 256)[::-1] for j in range(128)); dp = ''.join(bits(p.get(f'INITP_{j:02X}', '0'), 256)[::-1] for j in range(16))
        rows = [dp[pw*j:pw*j+pw][::-1] + d[dw*j:dw*j+dw][::-1] for j in range(2**aw)]
        open(f'{mem}/m{i}.mem', 'w').write('\n'.join(rows) + '\n'); x = f"reg [{w-1}:0] m{i} [0:{2**aw-1}]; initial $readmemb(\"{mem}/m{i}.mem\", m{i});"
        for z, addr, clk, en, we in (('A', 'ADDRARDADDR', 'CLKARDCLK', 'ENARDEN', 'WEA'), ('B', 'ADDRBWRADDR', 'CLKBWRCLK', 'ENBWREN', 'WEBWE')):
            a = cat(k[addr][lo:lo+aw]); W = k[we][:4]; ww = num(p['WRITE_WIDTH_' + z]); wr = ''
            if not const0(we):
                assert ww == w and p['WRITE_MODE_' + z] == 'READ_FIRST'; lanes = max(1, dw // 8); assert lanes > 1 or len(set(map(str, W))) == 1
                dn, dpn = {'A': ('DIADI', 'DIPADIP'), 'B': ('DIBDI', 'DIPBDIP')}[z]; lw = dw // lanes
                for j in range(lanes):
                    wr += f" if ({b(W[j])}) m{i}[{a}][{lw*j} +: {lw}] <= {cat(k[dn][lw*j:lw*j+lw])};"
                    if pw: wr += f" if ({b(W[j])}) m{i}[{a}][{dw+j}] <= {b(k[dpn][j])};"
            q = 'DO' + z + 'DO'; qp = 'DOP' + z + 'DOP'; Q = k.get(q, [])[:dw] + k.get(qp, [])[:pw]
            inv = z == 'A' and num(p.get('IS_CLKARDCLK_INVERTED', '0'))
            x += f"\nreg [{w-1}:0] q{z}{i} = 0; always @({'neg' if inv else 'pos'}edge {o(clk)}) if ({o(en)}) begin q{z}{i} <= m{i}[{a}];{wr} end"
            if len(Q) == w: x += f" assign {cat(Q)} = q{z}{i};"
            elif Q: assert len(Q) == dw; x += f" assign {cat(Q)} = q{z}{i}[{dw-1}:0];"
        L.append(x)
    elif t == 'DSP48E1':        # nothing registered, X:Y = the product, Z = 0, add
        assert all(num(v) == 0 for q, v in p.items() if q.endswith('REG')) and cat(k['OPMODE']) == "{1'b0,1'b0,1'b0,1'b0,1'b1,1'b0,1'b1}" and p['USE_MULT'] == 'MULTIPLY' and p['USE_DPORT'] == 'FALSE' and all(x == '0' for q in ('ALUMODE', 'CARRYIN', 'CARRYINSEL', 'INMODE') for x in k[q])
        L.append(f"wire signed [24:0] x{i} = {cat(k['A'][:25])}; wire signed [17:0] y{i} = {cat(k['B'])}; wire signed [47:0] z{i} = x{i} * y{i}; assign {cat(k['P'])} = z{i};")
    elif t == 'IOBUF': L.append(f"assign {o('O')} = {o('T')} | {o('I')};")      # a pad with a pull-up and nothing connected
    elif t in ('BUFG', 'IBUF', 'OBUF', 'OBUFT', 'IBUFDS'): L.append(f"assign {o('O')} = {o('I')};")
    else: sys.exit('cell not known: ' + t)
print(f'module {top}(' + ', '.join(f"{'output' if v['direction'] == 'inout' else v['direction']} [{len(v['bits'])-1}:0] {n}" for n, v in m['ports'].items()) + ');', file=out)
for v in m['ports'].values(): nets.update(x for x in v['bits'] if not isinstance(x, str))
for x in sorted(nets): print(f'wire n{x};', file=out)
for n, v in m['ports'].items():
    c = cat(v['bits']) if v['direction'] != 'inout' else '0'; print(f'assign {c} = {n};' if v['direction'] == 'input' else f'assign {n} = {c};', file=out)
print('\n'.join(L), file=out); print('endmodule', file=out); print(f'{len(L)} cells')
