# mkcomp.py <comp.ml> <out.ml>: the compiler with Ctrl-C (mkcore.py has the other half): it says "interrupted", stops printing a long value, and clears a line being typed
import sys
s=open(sys.argv[1]).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r('external array_length : \'a array -> int = "%array_length"\n','''external array_length : 'a array -> int = "%array_length"
(* Ctrl-C (fpga/vc707-ddr3): 0x300d is 1 while one is waiting, 0x300e if the last "index out of bounds" was one *)
let break_told = ref false
let break_waiting () = if io_read 0x300d = 1 then begin break_told := true; true end else false
let oob_text () = if io_read 0x300e = 1 then begin break_told := true; "interrupted" end else "index out of bounds"
''')
r('''    for i = 0 to array_length (magic v) - 1 do
      (if i > 0 then puts "; ");
      print_compiled t (array_get (magic v) i)
    done;
''','''    let i = ref 0 in
    while !i < array_length (magic v) do
      (if !i > 0 then puts "; ");
      if break_waiting () then begin puts "..."; i := array_length (magic v) end
      else begin print_compiled t (array_get (magic v) !i); i := !i + 1 end
    done;
''')
r('''      first := false;
      print_compiled t (array_get (magic !cell) 0);
      cell := array_get (magic !cell) 1
''','''      first := false;
      if break_waiting () then begin puts "..."; cell := magic 0 end
      else begin print_compiled t (array_get (magic !cell) 0); cell := array_get (magic !cell) 1 end
''')
r('Invalid_argument _ -> Err "index out of bounds"','Invalid_argument _ -> Err (oob_text ())')
r('Invalid_argument _ -> puts "error: index out of bounds"; newline ();','Invalid_argument _ -> puts "error: "; puts (oob_text ()); newline ();')
r('''    end else if c = 8 || c = 127 then begin
      if !uart_len > 0''','''    end else if c = 3 then begin                       (* Ctrl-C: already told of, or else there is only the line to clear *)
      if !break_told then break_told := false
      else begin puts "^C"; newline (); uart_len := 0; puts "# " end
    end else if c = 8 || c = 127 then begin
      if !uart_len > 0''')
open(sys.argv[2],'w').write(s)
