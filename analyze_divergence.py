#!/usr/bin/env python3
"""
Analyze divergences between C and Verilog OCaml interpreters.
"""

import re
import sys

def analyze_closurerec():
    """Analyze CLOSUREREC implementation differences."""
    print("=" * 80)
    print("CLOSUREREC IMPLEMENTATION ANALYSIS")
    print("=" * 80)
    print()
    
    print("C Implementation (interp.i, lines 2365-2398):")
    print("-" * 80)
    print("""
    case CLOSUREREC: {
      int nfuncs = *pc++;
      int nvars = *pc++;
      mlsize_t envofs = nfuncs * 3 - 1;
      mlsize_t blksize = envofs + nvars;
      
      // Key aspects:
      1. Reads TWO immediates: nfuncs and nvars
      2. Calculates envofs = nfuncs * 3 - 1
      3. Calculates blksize = envofs + nvars = (nfuncs * 3 - 1) + nvars
      4. If nvars > 0: pushes accu to stack
      5. Allocates block of size blksize
      6. Copies nvars from stack to fields starting at offset envofs
      7. Pushes result block to stack
      8. For each function i (0..nfuncs-1):
         - Sets field[i*3+0] = code pointer (pc + pc[i])
         - Sets field[i*3+1] = Val_int(envofs) where envofs changes per function
         - For i > 0: writes infix header at field[i*3] and pushes pointer
      9. Advances pc by nfuncs (reading offset table)
    """)
    print()
    
    print("Verilog Implementation (ocaml4142_vm.sv, lines 612-646):")
    print("-" * 80)
    print("""
    CLOSUREREC: begin
      if (imm == 1) begin  // Only handles nfuncs=1 case!
        // Reads offset from code_rdata (single byte)
        offset <= code_rdata;
        pc <= pc + 1;
        
        // Key aspects:
        1. Only reads ONE immediate (treated as nvars, but actually it's nfuncs!)
        2. Assumes nfuncs = 1 always
        3. Reads a single offset byte
        4. Calculates block size = 2 + nvars (for nfuncs=1: (1*3-1)+nvars = 2+nvars ✓)
        5. If nvars > 0: pushes accu to stack
        6. Sets state to S_CLOSUREREC_CALC
      end else begin
        // Multi-function case not implemented
        trap_valid <= 1'b1;
      end
    """)
    print()

def analyze_immediate_fetch():
    """Analyze immediate fetching logic."""
    print("=" * 80)
    print("IMMEDIATE FETCH ANALYSIS")
    print("=" * 80)
    print()
    
    print("C Implementation:")
    print("-" * 80)
    print("""
    For CLOSUREREC:
      int nfuncs = *pc++;  // Read first immediate (8-bit)
      int nvars = *pc++;   // Read second immediate (8-bit)
      
    Total: 2 bytes read after opcode
    """)
    print()
    
    print("Verilog Implementation (ocaml_4142_opcodes.svh):")
    print("-" * 80)
    print("""
    function automatic bit opcode_has_imm16(opcode_t op);
      unique case (op)
        APPTERM, CLOSURE, PUSHGETGLOBALFIELD,
          GETGLOBALFIELD, MAKEBLOCK, C_CALLN,
          BEQ, BNEQ, BLTINT, BLEINT, BGTINT, BGEINT,
          BULTINT, BUGEINT, GETPUBMET,
          CLOSUREREC  // Listed here!
          : opcode_has_imm16 = 1'b1;
    
    In S_FETCH_IMM (ocaml4142_vm.sv, line 288-294):
      if (opcode_has_imm16(opcode) || opcode == CLOSUREREC) begin
        // Fetch 2-byte immediate
        imm[15:8] <= code_rdata[7:0];
        pc <= pc + 1;
        if (opcode == CLOSUREREC) begin
          // CLOSUREREC has nfuncs and nvars
          nvars <= code_rdata[7:0];  // Second byte stored separately
        end
      end
      
    Problem: This reads imm (nfuncs) and nvars as a 16-bit word,
             but then only uses imm (the first byte) in CLOSUREREC handler!
    """)
    print()

def analyze_code_pointer_calculation():
    """Analyze code pointer calculation."""
    print("=" * 80)
    print("CODE POINTER CALCULATION")
    print("=" * 80)
    print()
    
    print("C Implementation:")
    print("-" * 80)
    print("""
    For function i:
      *p++ = (value) (pc + pc[i]);
      
    Where pc[i] is the i-th offset in the offset table.
    For the first function (i=0), this is pc + pc[0].
    """)
    print()
    
    print("Verilog Implementation (S_CLOSUREREC_CALC, line 1085):")
    print("-" * 80)
    print("""
    tgt = $signed(pc) + $signed(offset) - 1;  // Need -1 correction
    pending_field <= Make_codeptr(tgt);
    
    Problem: The -1 correction may be incorrect depending on where
             pc is pointing when offset is read.
    """)
    print()

def analyze_field_writing():
    """Analyze field writing logic."""
    print("=" * 80)
    print("FIELD WRITING LOGIC")
    print("=" * 80)
    print()
    
    print("C Implementation:")
    print("-" * 80)
    print("""
    For nfuncs=1, nvars>0:
    
    Block layout (size = 2 + nvars):
      [0] = code pointer (pc + offset)
      [1] = Val_int(envofs) = Val_int(2-1) = Val_int(1) 
            BUT WAIT - the C code shows:
            *p++ = Val_long(envofs);  where envofs = nfuncs*3-1 = 2
            
    Actually, looking more carefully at line 2388:
      *p++ = Val_long(envofs);  // envofs = 2 for nfuncs=1
      
    So field[1] should be Val_int(2), NOT a pointer to self!
    
    For multi-function CLOSUREREC, field[1] points back to the
    main closure block (at different offsets for different functions).
    
    Fields [2..2+nvars-1] = captured environment variables
    """)
    print()
    
    print("Verilog Implementation (S_HEAP_ALLOC_FIELDS, line 994-999):")
    print("-" * 80)
    print("""
    if (alloc_fields_left == alloc_wosize - 1) begin
      // field1: for CLOSUREREC, point to self; for CLOSURE, use env
      if (opcode == CLOSUREREC) begin
        heap_mem[hp] <= Ptr_of_heap_index(alloc_base);  // Self pointer!
      end else begin
        heap_mem[hp] <= env; // normal CLOSURE case
      end
    end
    
    CRITICAL BUG: This writes a pointer to self instead of Val_int(envofs)!
    """)
    print()

def analyze_stack_handling():
    """Analyze stack handling."""
    print("=" * 80)
    print("STACK HANDLING")
    print("=" * 80)
    print()
    
    print("C Implementation:")
    print("-" * 80)
    print("""
    if (nvars > 0) *--sp = accu;           // Push accu if nvars > 0
    
    // ... allocation ...
    
    p = &Field(accu, envofs);
    for (i = 0; i < nvars; i++, p++) 
      *p = sp[i];                          // Copy nvars from stack
      
    sp += nvars;                           // Pop nvars
    
    *--sp = accu;                          // Push result closure
    
    for (i = 1; i < nfuncs; i++) {
      *--sp = (value) p;                   // Push additional closures
    }
    """)
    print()
    
    print("Verilog Implementation (lines 624-627, 1024-1033):")
    print("-" * 80)
    print("""
    if (nvars > 0) begin
      sp <= sp - 1;
      stack_mem[sp - 1] <= accu;           // Push accu if nvars > 0
    end
    
    // In S_HEAP_ALLOC_FIELDS, copy from stack:
    if (opcode == CLOSUREREC && closure_nvars > 0 && closure_i < closure_nvars) begin
      heap_mem[hp] <= stack_mem[sp + closure_i];  // Copy from sp+0, sp+1, ...
      
    // Then in finalization:
    if (closure_nvars > 0) begin
      // Pop captured variables, then push closure: net effect is sp = sp + nvars - 1
      sp <= sp + closure_nvars - 1;
      stack_mem[sp + closure_nvars - 1] <= Ptr_of_heap_index(alloc_base);
    end else begin
      sp <= sp - 1;
      stack_mem[sp - 1] <= Ptr_of_heap_index(alloc_base);
    end
    
    This looks mostly correct for the stack operations.
    """)
    print()

def main():
    print()
    print("╔" + "=" * 78 + "╗")
    print("║" + " " * 78 + "║")
    print("║" + "  DIVERGENCE ANALYSIS: C vs Verilog OCaml Interpreters".center(78) + "║")
    print("║" + " " * 78 + "║")
    print("╚" + "=" * 78 + "╝")
    print()
    
    analyze_closurerec()
    analyze_immediate_fetch()
    analyze_code_pointer_calculation()
    analyze_field_writing()
    analyze_stack_handling()
    
    print("=" * 80)
    print("SUMMARY OF CRITICAL DIVERGENCES")
    print("=" * 80)
    print()
    print("1. IMMEDIATE READING:")
    print("   C: Reads nfuncs, then nvars (2 separate bytes)")
    print("   Verilog: Reads as 16-bit immediate but treats first byte as nvars")
    print("   Impact: The interpretation of the immediates is swapped/confused")
    print()
    print("2. MULTI-FUNCTION SUPPORT:")
    print("   C: Supports nfuncs > 1, creates multiple closure pointers")
    print("   Verilog: Only supports nfuncs=1, traps on nfuncs > 1")
    print("   Impact: Cannot handle mutually recursive function definitions")
    print()
    print("3. FIELD[1] CONTENT (MOST CRITICAL BUG):")
    print("   C: Writes Val_int(envofs) where envofs = nfuncs*3-1")
    print("      For nfuncs=1: Val_int(2)")
    print("   Verilog: Writes Ptr_of_heap_index(alloc_base) - a self-pointer!")
    print("   Impact: Runtime will interpret field[1] incorrectly")
    print("           This is a WRONG VALUE that breaks closure semantics")
    print()
    print("4. CODE POINTER CALCULATION:")
    print("   C: pc + pc[i] (where pc[i] is offset from table)")
    print("   Verilog: $signed(pc) + $signed(offset) - 1")
    print("   Impact: The -1 may be incorrect, depends on pc pipeline position")
    print()
    print("5. OFFSET TABLE READING:")
    print("   C: Reads nfuncs bytes from offset table (pc[0]..pc[nfuncs-1])")
    print("   Verilog: Reads single offset byte from code_rdata")
    print("   Impact: Only handles simple case, no offset table iteration")
    print()
    print("=" * 80)
    print()
    
    return 0

if __name__ == "__main__":
    sys.exit(main())
