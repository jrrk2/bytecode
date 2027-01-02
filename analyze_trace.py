#!/usr/bin/env python3
"""
Analyze trace file to find CLOSUREREC executions and verify field values.
"""

import re
import sys

# Opcode definitions from ocaml_4142_opcodes.svh
OPCODES = {
    0: "ACC0", 1: "ACC1", 2: "ACC2", 3: "ACC3", 4: "ACC4", 5: "ACC5", 6: "ACC6", 7: "ACC7",
    8: "ACC", 9: "PUSH",
    10: "PUSHACC0", 11: "PUSHACC1", 12: "PUSHACC2", 13: "PUSHACC3",
    14: "PUSHACC4", 15: "PUSHACC5", 16: "PUSHACC6", 17: "PUSHACC7",
    18: "PUSHACC", 19: "POP", 20: "ASSIGN",
    21: "ENVACC1", 22: "ENVACC2", 23: "ENVACC3", 24: "ENVACC4", 25: "ENVACC",
    26: "PUSHENVACC1", 27: "PUSHENVACC2", 28: "PUSHENVACC3", 29: "PUSHENVACC4", 30: "PUSHENVACC",
    31: "PUSH_RETADDR", 32: "APPLY", 33: "APPLY1", 34: "APPLY2", 35: "APPLY3",
    36: "APPTERM", 37: "APPTERM1", 38: "APPTERM2", 39: "APPTERM3",
    40: "RETURN", 41: "RESTART", 42: "GRAB",
    43: "CLOSURE", 44: "CLOSUREREC",
    45: "OFFSETCLOSUREM3", 46: "OFFSETCLOSURE0", 47: "OFFSETCLOSURE3", 48: "OFFSETCLOSURE",
    49: "PUSHOFFSETCLOSUREM3", 50: "PUSHOFFSETCLOSURE0",
    51: "PUSHOFFSETCLOSURE3", 52: "PUSHOFFSETCLOSURE",
    53: "GETGLOBAL", 54: "PUSHGETGLOBAL", 55: "GETGLOBALFIELD", 56: "PUSHGETGLOBALFIELD", 57: "SETGLOBAL",
    58: "ATOM0", 59: "ATOM", 60: "PUSHATOM0", 61: "PUSHATOM",
    62: "MAKEBLOCK", 63: "MAKEBLOCK1", 64: "MAKEBLOCK2", 65: "MAKEBLOCK3", 66: "MAKEFLOATBLOCK",
    67: "GETFIELD0", 68: "GETFIELD1", 69: "GETFIELD2", 70: "GETFIELD3", 71: "GETFIELD", 72: "GETFLOATFIELD",
    73: "SETFIELD0", 74: "SETFIELD1", 75: "SETFIELD2", 76: "SETFIELD3", 77: "SETFIELD", 78: "SETFLOATFIELD",
    79: "VECTLENGTH", 80: "GETVECTITEM", 81: "SETVECTITEM",
    82: "GETBYTESCHAR", 83: "SETBYTESCHAR",
    84: "BRANCH", 85: "BRANCHIF", 86: "BRANCHIFNOT", 87: "SWITCH", 88: "BOOLNOT",
    89: "PUSHTRAP", 90: "POPTRAP", 91: "RAISE",
    92: "CHECK_SIGNALS",
    93: "C_CALL1", 94: "C_CALL2", 95: "C_CALL3", 96: "C_CALL4", 97: "C_CALL5", 98: "C_CALLN",
    99: "CONST0", 100: "CONST1", 101: "CONST2", 102: "CONST3", 103: "CONSTINT",
    104: "PUSHCONST0", 105: "PUSHCONST1", 106: "PUSHCONST2", 107: "PUSHCONST3", 108: "PUSHCONSTINT",
    109: "NEGINT", 110: "ADDINT", 111: "SUBINT", 112: "MULINT", 113: "DIVINT", 114: "MODINT",
    115: "ANDINT", 116: "ORINT", 117: "XORINT", 118: "LSLINT", 119: "LSRINT", 120: "ASRINT",
    121: "EQ", 122: "NEQ", 123: "LTINT", 124: "LEINT", 125: "GTINT", 126: "GEINT",
    127: "OFFSETINT", 128: "OFFSETREF", 129: "ISINT",
    130: "GETMETHOD",
    131: "BEQ", 132: "BNEQ", 133: "BLTINT", 134: "BLEINT", 135: "BGTINT", 136: "BGEINT",
    137: "ULTINT", 138: "UGEINT",
    139: "BULTINT", 140: "BUGEINT",
    141: "GETPUBMET", 142: "GETDYNMET",
    143: "STOP",
    144: "EVENT", 145: "BREAK",
    146: "RERAISE", 147: "RAISE_NOTRACE",
    148: "GETSTRINGCHAR"
}

def parse_trace(filename):
    """Parse trace file into list of (address, value) tuples."""
    with open(filename, 'r') as f:
        content = f.read()
    
    # Extract all (addr, value) pairs
    pattern = r'\((\d+),(0x[0-9a-fA-F]+)\)'
    matches = re.findall(pattern, content)
    
    trace = []
    for addr, val in matches:
        addr = int(addr)
        val = int(val, 16)
        # Handle sign extension for negative values
        if val >= 0x80000000:
            val = val - 0x100000000
        trace.append((addr, val))
    
    return trace

def find_closurerec(trace):
    """Find CLOSUREREC instructions in the trace."""
    closurerec_locations = []
    
    for i, (addr, val) in enumerate(trace):
        if val == 44:  # CLOSUREREC opcode
            closurerec_locations.append((i, addr))
            print(f"\nFound CLOSUREREC at trace index {i}, bytecode address {addr}")
            
            # Show next few bytes (nfuncs, nvars, offset)
            if i + 3 < len(trace):
                nfuncs = trace[i+1][1]
                nvars = trace[i+2][1]
                offset = trace[i+3][1]
                print(f"  nfuncs = {nfuncs}")
                print(f"  nvars = {nvars}")
                print(f"  offset = {offset}")
                print(f"  Expected block size = {(nfuncs*3-1) + nvars}")
                print(f"  Expected field[1] = Val_int({nfuncs*3-1}) = {((nfuncs*3-1)<<1)|1} = 0x{((nfuncs*3-1)<<1)|1:08x}")
    
    return closurerec_locations

def analyze_heap_values(trace):
    """Look for patterns that might be heap allocations."""
    print("\n" + "="*80)
    print("LOOKING FOR HEAP ALLOCATION PATTERNS")
    print("="*80)
    
    # Look for sequences that might be closure headers
    # Closure tag is typically 247 (0xF7)
    for i in range(len(trace) - 5):
        addr, val = trace[i]
        
        # Check if this looks like it could be a closure header
        # OCaml header format: (size << 10) | (color << 8) | tag
        # For tag=247 (closure), we'd expect low byte to be 0xF7
        if (val & 0xFF) == 0xF7:
            size = (val >> 10) & 0x3FFFFF
            if size >= 2 and size <= 10:  # Reasonable closure size
                print(f"\nPossible closure header at trace[{i}], addr={addr}:")
                print(f"  Header value: 0x{val:08x}")
                print(f"  Size: {size} words")
                print(f"  Tag: {val & 0xFF} (CLOSURE)")
                
                # Show next few words (likely fields)
                for j in range(1, min(size+1, 6)):
                    if i+j < len(trace):
                        field_addr, field_val = trace[i+j]
                        print(f"  Field[{j-1}] @ addr {field_addr}: 0x{field_val:08x}", end='')
                        
                        # Check if it's a tagged int
                        if field_val & 1:
                            int_val = field_val >> 1
                            print(f" = Val_int({int_val})")
                        else:
                            print(f" = pointer/block")

def main():
    if len(sys.argv) > 1:
        trace_file = sys.argv[1]
    else:
        trace_file = '/mnt/user-data/uploads/test_ops_no_refs.vtrace'
    
    print(f"Analyzing trace file: {trace_file}")
    print("="*80)
    
    trace = parse_trace(trace_file)
    print(f"Loaded {len(trace)} trace entries")
    
    # Find CLOSUREREC instructions
    closurerec_locs = find_closurerec(trace)
    
    if closurerec_locs:
        print(f"\nFound {len(closurerec_locs)} CLOSUREREC instruction(s)")
    else:
        print("\nNo CLOSUREREC instructions found in trace")
    
    # Look for heap allocations
    analyze_heap_values(trace)
    
    return 0

if __name__ == "__main__":
    sys.exit(main())
