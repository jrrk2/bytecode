#!/usr/bin/env python3
"""Generate comp.ml preloaded images for the synthgui ethmin build.

The input images are produced by comp-image in the sibling Makefile.  Paths
are arguments so the same flow can be used with a new comp.ml without changing
the generator.  The code RAM always has 131072 words: four 32K x1 RAMB36
blocks, with zero-filled writable headroom after the program.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--image', type=Path, required=True,
                    help='directory containing program.hex, heap.hex, globals.hex')
parser.add_argument('--loader', type=Path, required=True,
                    help='directory containing the netboot resident ROM images')
parser.add_argument('--src', type=Path, required=True,
                    help='output directory for the ethmin RTL and generated ROMs')
parser.add_argument('--repo', type=Path, required=True,
                    help='bytecode repository root')
args = parser.parse_args()
IMG = args.image
LOADER = args.loader
SRC = args.src
REPO = args.repo
SRC.mkdir(parents=True, exist_ok=True)


def read_hex(path):
    words = []
    for line in Path(path).read_text().splitlines():
        line = line.split('//')[0].strip()
        if line:
            words.append(int(line, 16))
    return words


def init_params(words, bit, depth_block):
    """RAMB36 INIT lines for one x1 bit plane in one 32K-word block."""
    block_words = words[depth_block * 32768:(depth_block + 1) * 32768]
    out = []
    for ln in range(128):
        value = 0
        for j in range(256):
            a = ln * 256 + j
            if a < len(block_words) and ((block_words[a] >> bit) & 1):
                value |= 1 << j
        if value:
            out.append(f'.INIT_{ln:02X}(256\'h{value:064x})')
    return out


code = read_hex(IMG / 'program.hex')
heap = read_hex(IMG / 'heap.hex')
globals_ = read_hex(IMG / 'globals.hex')
if len(code) > 131072:
    raise SystemExit(f'{IMG / "program.hex"}: {len(code)} words exceed the 131072-word code RAM')

# The resident sequencer's ROM description is three words followed by the
# heap and globals images.
comp_data = [len(heap), len(globals_), len(code)] + heap + globals_
comp_data_hex = SRC / 'comp-data.hex'
comp_data_hex.write_text(''.join(f'{w:08x}\n' for w in comp_data))
subprocess.run([
    sys.executable, str(REPO / 'tools/gen_rom_bram.py'),
    str(comp_data_hex), str(SRC / 'comp_data_bram.v'), 'comp_data_rom_bram'
], check=True)

out = [
    '// Generated temporary comp.ml code RAM: 131072 words, writable, x1 RAMB36E1.',
    f'// The first {len(code)} words are comp.ml; the remaining {131072 - len(code)} words are zeroed headroom.',
    '`default_nettype none',
]

# Each depth block is a separate module so its INIT parameters are constants.
# There are 32 x1 RAMB36E1 instances per 32K-word block, 128 instances total.
for d in range(4):
    out += [
        f'module prog_code_block_{d} (',
        '\tinput wire clk,',
        '\tinput wire [14:0] a_addr,',
        '\toutput wire [31:0] a_q,',
        '\tinput wire b_en,',
        '\tinput wire [14:0] b_addr,',
        '\tinput wire [3:0] b_be,',
        '\tinput wire [31:0] b_data,',
        '\toutput wire [31:0] b_q',
        ');',
        '\twire [31:0] qa, qb;',
    ]
    for bit in range(32):
        params = [
            '.RAM_MODE("TDP")',
            '.READ_WIDTH_A(1)', '.READ_WIDTH_B(1)',
            '.WRITE_WIDTH_A(1)', '.WRITE_WIDTH_B(1)',
            '.WRITE_MODE_A("READ_FIRST")', '.WRITE_MODE_B("READ_FIRST")',
            '.DOA_REG(0)', '.DOB_REG(0)', '.SIM_DEVICE("7SERIES")',
        ] + init_params(code, bit, d)
        out += [
            '\tRAMB36E1 #(' + ', '.join(params) + f') b{bit} (',
            '\t\t.CLKARDCLK(clk), .CLKBWRCLK(clk),',
            '\t\t.ENARDEN(1\'b1), .ENBWREN(b_en),',
            '\t\t.REGCEAREGCE(1\'b0), .REGCEB(1\'b0),',
            '\t\t.RSTRAMARSTRAM(1\'b0), .RSTRAMB(1\'b0),',
            '\t\t.RSTREGARSTREG(1\'b0), .RSTREGB(1\'b0),',
            '\t\t.ADDRARDADDR({1\'b0, a_addr}), .ADDRBWRADDR({1\'b0, b_addr}),',
            '\t\t.DIADI(32\'b0), .DIPADIP(4\'b0),',
            f'\t\t.DIBDI({{31\'b0, b_data[{bit}]}}), .DIPBDIP(4\'b0),',
            f'\t\t.WEA(4\'b0), .WEBWE({{8{{b_be[{bit // 8}]}}}}),',
            f'\t\t.DOADO(qa[{bit}]), .DOPADOP(), .DOBDO(qb[{bit}]), .DOPBDOP(),',
            '\t\t.CASCADEINA(1\'b0), .CASCADEINB(1\'b0), .CASCADEOUTA(), .CASCADEOUTB(),',
            '\t\t.INJECTDBITERR(1\'b0), .INJECTSBITERR(1\'b0),',
            '\t\t.DBITERR(), .SBITERR(), .ECCPARITY(), .RDADDRECC());',
        ]
    out += [
        '\tassign a_q = qa;',
        '\tassign b_q = qb;',
        'endmodule',
    ]

out += [
    'module prog_code_bram (',
    '\tinput wire clk,',
    '\tinput wire [16:0] a_addr,',
    '\toutput wire [31:0] a_q,',
    '\tinput wire b_en,',
    '\tinput wire [16:0] b_addr,',
    '\tinput wire [3:0] b_be,',
    '\tinput wire [31:0] b_data,',
    '\toutput wire [31:0] b_q',
    ');',
    '\treg [1:0] a_sel, b_sel;',
    '\talways @(posedge clk) begin',
    '\t\ta_sel <= a_addr[16:15];',
    '\t\tif (b_en) b_sel <= b_addr[16:15];',
    '\tend',
    '\twire [31:0] aq [0:3];',
    '\twire [31:0] bq [0:3];',
]
for d in range(4):
    out += [
        f'\tprog_code_block_{d} block_{d} (',
        f'\t\t.clk(clk), .a_addr(a_addr[14:0]), .a_q(aq[{d}]),',
        f'\t\t.b_en(b_en && b_addr[16:15] == 2\'d{d}), .b_addr(b_addr[14:0]),',
        f'\t\t.b_be(b_be), .b_data(b_data), .b_q(bq[{d}]));',
    ]
out += [
    '\tassign a_q = aq[a_sel];',
    '\tassign b_q = bq[b_sel];',
    'endmodule',
    '`default_nettype wire',
]
(SRC / 'prog_code_bram.v').write_text('\n'.join(out) + '\n')

# Keep the normal netboot resident ROMs as a fallback.  The preload mux in the
# ethmin core selects comp_data_bram.v only when PRELOAD_COMP is defined.
for name in ['program_bram.v', 'program.hex', 'program.vh', 'data_bram.v', 'data.hex']:
    (SRC / name).write_bytes((LOADER / name).read_bytes())

layout = {
    'code_words': len(code),
    'code_capacity_words': 131072,
    'code_headroom_words': 131072 - len(code),
    'heap_words': len(heap),
    'globals_words': len(globals_),
    'comp_data_words': len(comp_data),
    'program_sha256': hashlib.sha256((IMG / 'program.hex').read_bytes()).hexdigest(),
    'heap_sha256': hashlib.sha256((IMG / 'heap.hex').read_bytes()).hexdigest(),
    'globals_sha256': hashlib.sha256((IMG / 'globals.hex').read_bytes()).hexdigest(),
}
(SRC / 'comp-layout.json').write_text(json.dumps(layout, indent=2) + '\n')
print(json.dumps(layout, indent=2))
print('generated', SRC / 'prog_code_bram.v', (SRC / 'prog_code_bram.v').stat().st_size, 'bytes')
