(* ---- what the loader does with it ---- *)
let ddr_addr hi lo = dd_write 0x3000 lo; dd_write 0x3001 hi              (* a word's address: high 12 bits, low 16 *)
let ddr_bad = ref 0
(* each word tested holds its own address, then the complement of it: n words, one every step words, from 1 MB up: below that an
   address is block RAM, and this program's own heap *)
let ddr_test n step =
  for pass = 0 to 1 do
    let x = if pass = 0 then 0 else 0xFFFF in
    let hi = ref 4 and lo = ref 0 in
    for i = 1 to n do
      ddr_addr !hi !lo; dd_write 0x3002 (!lo lxor x); dd_write 0x3003 (!hi lxor x lxor 0x5A00);
      lo := !lo + step; hi := (!hi + !lo lsr 16) land 0xFFF; lo := !lo land 0xFFFF
    done;
    hi := 4; lo := 0;
    for i = 1 to n do
      ddr_addr !hi !lo;
      let l = dd_read 0x3002 in
      if l <> !lo lxor x || dd_read 0x3003 <> !hi lxor x lxor 0x5A00 then ddr_bad := !ddr_bad + 1;
      lo := !lo + step; hi := (!hi + !lo lsr 16) land 0xFFF; lo := !lo land 0xFFFF
    done
  done
(* calibrate (once: the DDR3 outlives the program that runs next), test, and give the next program its heap there *)
let ddr3_boot () =
  if dd_read 0x3004 land 1 = 0 then begin
    let t0 = dd_read 0x1006 in
    ddr3_init ();
    while dd_read 0x3004 land 1 = 0 do () done;
    dd_puts "DDR3: calibrated in "; dd_dec (dd_read 0x1006 - t0); dd_puts " ms; testing: ";
    ddr_test 65536 1;                           (* 256 KB, every word: twice the cache, or it would never be read back *)
    ddr_test 32736 8192;                         (* and every 32 KB to the top of the 1 GB: with the first, every address line by itself *)
    if !ddr_bad = 0 then dd_puts "OK\n" else begin csr_w init_error 1; dd_dec !ddr_bad; dd_puts " words wrong\n" end
  end;
  if !ddr_bad = 0 && dd_read 0x3004 < 2 then begin dd_write 0x3005 1; dd_puts "DDR3: 1 GB, programs' heaps are there\n" end
  else dd_puts "DDR3: not used\n"
