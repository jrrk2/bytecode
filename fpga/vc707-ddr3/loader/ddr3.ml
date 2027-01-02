(* ddr3: brings up the 1 GB DDR3 SODIMM and calibrates its PHY.  This is LiteX's liblitedram (sdram.c, accessors.c: BSD licence,
   Copyright (c) 2013-2020 Florent Kermarrec, 2013-2014 Sebastien Bourdeauducq and the others named there) converted to OCaml, for the
   configuration xc7-bitstream-tools' vc707-litex-romlinux uses: V7DDRPHY, 8 byte lanes, 4 phases, 32 delay taps, 8 bitslips.  Each function keeps its C name
   without the sdram_ prefix, makes the same register accesses in the same order and prints the same text; fpga/vc707-ddr3/test
   runs the two side by side.  What the C selects by #if for other PHYs is left out.

   Registers are 32 bits and an int here is 31, so a register is two 16-bit halves in the I/O space (ddr_bridge.v):
     0x4000 + 2*(byte address/4)      the low half;  writing it writes the register, reading it reads the register
     ... + 1                          the high half: write it before the low half (0 if you do not), read it after
   The registers' addresses and the power-up sequence are from gen_litedram.py (csr.csv, sdram_phy.h). *)

external dd_read : int -> int = "vm_io_read"
external dd_write : int -> int -> unit = "vm_io_write"
external dd_vect : int -> 'a -> 'a array = "caml_make_vect"
external dd_get : 'a array -> int -> 'a = "%array_safe_get"
external dd_set : 'a array -> int -> 'a -> unit = "%array_safe_set"
external dd_neg : int -> int = "%negint"

(* ---- registers: byte address / 4, times 2 ---- *)
let csr_w a v = dd_write (0x4000 + a) v                                  (* v below 65536 *)
let csr_w32 a hi lo = dd_write (0x4001 + a) hi; dd_write (0x4000 + a) lo
let csr_r a = dd_read (0x4000 + a)                                       (* the low half *)
let csr_rhi a = dd_read (0x4001 + a)                                     (* of the register read last *)

let init_done = 0x000  let init_error = 0x002
let phy_rst = 0x400  let dly_sel = 0x402  let half_sys8x_taps = 0x404  let wlevel_en = 0x406  let wlevel_strobe = 0x408
let cdly_rst = 0x40A  let cdly_inc = 0x40C  let rdly_dq_rst = 0x40E  let rdly_dq_inc = 0x410  let rdly_dq_bitslip_rst = 0x412
let rdly_dq_bitslip = 0x414  let wdly_dq_rst = 0x416  let wdly_dq_inc = 0x418  let wdly_dqs_rst = 0x41A  let wdly_dqs_inc = 0x41C
let wdly_dq_bitslip_rst = 0x41E  let wdly_dq_bitslip = 0x420  let phy_rdphase = 0x422  let phy_wrphase = 0x424
let dfii_control = 0x800
(* phase p's registers are 0x18 further on for each phase *)
let pi_command p = 0x802 + 0x18 * p  let pi_issue p = 0x804 + 0x18 * p  let pi_address p = 0x806 + 0x18 * p
let pi_baddress p = 0x808 + 0x18 * p  let pi_wrdata p = 0x80A + 0x18 * p  let pi_rddata p = 0x812 + 0x18 * p

(* the controller's settings: sdram_phy.h *)
let modules = 8  let delays = 32  let bitslips = 8  let phases = 4
let cs = 1  let we = 2  let cas = 4  let ras = 8  let wrdata = 0x10  let rddata = 0x20

(* C's loops of nops at 100 MHz are of some 30 ns; one turn of this one is ten times that at 33 MHz *)
let cdelay n = for i = 0 to n lsr 3 do () done

(* ---- printing ---- *)
let dd_puts = uart_puts
let dd_dec n = if n < 0 then begin dd_puts "-"; uart_dec (0 - n) end else uart_dec n
let dd_dec2 n = if n < 10 then dd_puts "0"; uart_dec n
let print_scan_errors errors = dd_puts (if errors = 0 then "1" else "0")

(* ---- DFII: commands to the SDRAM from software ---- *)
let command_px p v = csr_w (pi_command p) v; csr_w (pi_issue p) 1
let software_control_on () =
  if csr_r dfii_control <> 0xE then begin csr_w dfii_control 0xE; dd_puts "Switching SDRAM to software control.\n" end
let software_control_off () =
  if csr_r dfii_control <> 1 then begin csr_w dfii_control 1; dd_puts "Switching SDRAM to hardware control.\n" end
let mode_register_write reg value =
  csr_w (pi_address 0) value; csr_w (pi_baddress 0) reg; command_px 0 (ras lor cas lor we lor cs)

(* ---- the delays and bitslips, a byte lane at a time (accessors.c) ---- *)
let clock_delay = ref 0
let inc_clock_delay () = clock_delay := (!clock_delay + 1) land (delays - 1); csr_w cdly_inc 1; cdelay 100
let rst_clock_delay () = clock_delay := 0; csr_w cdly_rst 1; cdelay 100
(* an action is the one or two registers it writes, and whether it then waits; 0 is no second register (a done flag is never one) *)
let leveling_action m a =
  csr_w dly_sel (1 lsl m);
  (match a with
   | 0 -> csr_w rdly_dq_inc 1
   | 1 -> csr_w rdly_dq_rst 1
   | 2 -> csr_w wdly_dq_inc 1; cdelay 100
   | 3 -> csr_w wdly_dq_rst 1; cdelay 100
   | 4 -> csr_w wdly_dq_inc 1; cdelay 100; csr_w wdly_dqs_inc 1; cdelay 100
   | 5 -> csr_w wdly_dq_rst 1; cdelay 100; csr_w wdly_dqs_rst 1; cdelay 100
   | 6 -> csr_w rdly_dq_bitslip 1
   | 7 -> csr_w rdly_dq_bitslip_rst 1
   | 8 -> csr_w wdly_dq_bitslip 1
   | _ -> csr_w wdly_dq_bitslip_rst 1);
  csr_w dly_sel 0
let read_inc_dq_delay = 0  let read_rst_dq_delay = 1  let write_inc_dq_delay = 2  let write_rst_dq_delay = 3
let write_inc_delay = 4  let write_rst_delay = 5  let read_inc_dq_bitslip = 6  let read_rst_dq_bitslip = 7
let write_inc_dq_bitslip = 8  let write_rst_dq_bitslip = 9

(* ---- the test pattern: 64 pseudo-random bytes for each of three seeds, written and read back as one burst ---- *)
let seeds = [| 42; 84; 36 |]
let lfsr_hi = ref 0  let lfsr_lo = ref 0
let lfsr () =                                     (* lfsr(32, prev), taps 0x80200003 *)
  let hi = !lfsr_hi and lo = !lfsr_lo in
  let hi' = hi lsr 1 and lo' = (lo lsr 1) lor ((hi land 1) lsl 15) in
  if lo land 1 = 1 then begin lfsr_hi := hi' lxor 0x8020; lfsr_lo := lo' lxor 3 end
  else begin lfsr_hi := hi'; lfsr_lo := lo' end
let pattern_half () =                             (* two bytes, the first in the low half *)
  let v = ref 0 in
  for bit = 0 to 15 do lfsr (); v := !v lor ((!lfsr_lo land 1) lsl bit) done; !v
(* 32 halves a seed: phase, then word, then low half and high half.  The C makes them again for every burst. *)
let patterns = dd_vect 96 0
let make_patterns () =
  for s = 0 to 2 do
    lfsr_hi := 0; lfsr_lo := dd_get seeds s;
    for i = 0 to 31 do dd_set patterns (32 * s + i) (pattern_half ()) done
  done
let popcount8 x =
  let x = x - ((x lsr 1) land 0x55) in
  let x = (x land 0x33) + ((x lsr 2) land 0x33) in
  (x + (x lsr 4)) land 0x0F

let activate_test_row () =
  csr_w (pi_address 0) 0; csr_w (pi_baddress 0) 0; command_px 0 (ras lor cs); cdelay 15
let precharge_test_row () =
  csr_w (pi_address 0) 0; csr_w (pi_baddress 0) 0; command_px 0 (ras lor we lor cs); cdelay 15

(* one burst of seed s; the number of wrong bits in byte lane m.  Word k of a phase (bytes 4k..4k+3) is the register 3-k
   words after the first: the registers are big-endian *)
let write_read_check_test_pattern m s =
  activate_test_row ();
  let base = 32 * s in
  for p = 0 to phases - 1 do
    for k = 0 to 3 do
      let i = base + 8 * p + 2 * k in
      csr_w32 (pi_wrdata p + 2 * (3 - k)) (dd_get patterns (i + 1)) (dd_get patterns i)
    done
  done;
  csr_w (pi_address (csr_r phy_wrphase)) 0;
  csr_w (pi_baddress (csr_r phy_wrphase)) 0;
  command_px (csr_r phy_wrphase) (cas lor we lor cs lor wrdata);
  cdelay 15;
  csr_w (pi_address (csr_r phy_rdphase)) 0;
  csr_w (pi_baddress (csr_r phy_rdphase)) 0;
  command_px (csr_r phy_rdphase) (cas lor cs lor rddata);
  cdelay 15;
  precharge_test_row ();
  let errors = ref 0 in
  let w = m lsr 2 and high = m land 2 <> 0 and sh = (m land 1) lsl 3 in
  for p = 0 to phases - 1 do
    for k = 0 to 3 do
      let a = pi_rddata p + 2 * (3 - k) in
      let lo = csr_r a in
      if k land 1 = w then begin                  (* the lane's byte of each edge: bytes m and m+8 *)
        let v = if high then csr_rhi a else lo in
        let want = dd_get patterns (base + 8 * p + 2 * k + (if high then 1 else 0)) in
        errors := !errors + popcount8 (((v lxor want) lsr sh) land 0xFF)
      end
    done
  done;
  !errors
let run_test_pattern m =
  let a = write_read_check_test_pattern m 0 in
  let b = write_read_check_test_pattern m 1 in
  a + b + write_read_check_test_pattern m 2

(* ---- leveling: the longest run of delays that work, and the middle of it ---- *)
let leveling_center_module m show_short show_long rst_delay inc_delay =
  let delay_min = ref (0 - 1) and delay_max = ref (0 - 1) and cur_delay_min = ref (0 - 1) in
  if show_long then begin dd_puts "m"; dd_dec m; dd_puts ": |" end;
  let delay = ref 0 and working = ref false and go = ref true in
  leveling_action m rst_delay;
  while !go do                                    (* the smallest that works, and the next one too *)
    let errors = run_test_pattern m in
    let last_working = !working in
    working := errors = 0;
    if show_long then print_scan_errors errors;
    if !working && last_working && !delay_min < 0 then begin delay_min := !delay - 1; go := false end
    else begin
      delay := !delay + 1;
      if !delay >= delays then go := false else leveling_action m inc_delay
    end
  done;
  delay_max := !delay_min; cur_delay_min := !delay_min;
  go := true;
  while !go do                                    (* the longest run *)
    let errors = run_test_pattern m in
    if show_long then print_scan_errors errors;
    if errors = 0 then begin
      if !delay - !cur_delay_min > !delay_max - !delay_min then begin delay_min := !cur_delay_min; delay_max := !delay end
    end else cur_delay_min := !delay + 1;
    delay := !delay + 1;
    if !delay >= delays then go := false else leveling_action m inc_delay
  done;
  if !delay_max < 0 then delay_max := !delay;
  if show_long then dd_puts "| ";
  let delay_mid = (!delay_min + !delay_max) / 2 mod delays and delay_range = (!delay_max - !delay_min) / 2 in
  if show_short then
    if !delay_min < 0 then dd_puts "delays: -"
    else begin dd_puts "delays: "; dd_dec2 delay_mid; dd_puts "+-"; dd_dec2 delay_range end;
  if show_long then dd_puts "\n";
  if !delay_min >= 0 then begin                   (* set it and check *)
    let retries = ref 8 in
    while !retries > 0 do
      leveling_action m rst_delay; cdelay 100;
      for i = 1 to delay_mid do leveling_action m inc_delay; cdelay 100 done;
      if run_test_pattern m = 0 then retries := 0 else retries := !retries - 1
    done
  end

(* ---- write leveling: DQS against CK, lane by lane, with the delay of CK itself chosen first ---- *)
let tck_taps = ref 0
let dat_delays = dd_vect 8 0
let taps_scan = dd_vect 32 false
let write_leveling_on () = mode_register_write 1 (6 lxor 0x80); csr_w wlevel_en 1
let write_leveling_off () = mode_register_write 1 6; csr_w wlevel_en 0
let write_leveling_sample m loops =
  let ones = ref 0 in
  for k = 1 to loops do
    csr_w wlevel_strobe 1; cdelay 100;
    let hit = ref false in                        (* byte 8 + m of phase 0 *)
    for k = 0 to 3 do
      let a = pi_rddata 0 + 2 * (3 - k) in
      let lo = csr_r a in
      if k = 2 + (m lsr 2) then begin
        let v = if m land 2 <> 0 then csr_rhi a else lo in
        hit := (v lsr ((m land 1) lsl 3)) land 0xFF <> 0
      end
    done;
    if !hit then ones := !ones + 1
  done;
  !ones > loops - !ones
(* the start of the longest run of 1s; -1 if there is none that can be trusted *)
let write_leveling_find_delay scan_stop =
  let active = ref false and start = ref 0 and best_start = ref 0 and best_count = ref (0 - 1) in
  for j = 0 to scan_stop do
    if !active then begin
      if j = scan_stop || not (dd_get taps_scan j) then begin
        active := false;
        let count = j - !start in
        if count > !best_count then begin best_start := !start; best_count := count end
      end
    end else if j <> scan_stop && dd_get taps_scan j then begin active := true; start := j end
  done;
  if (!best_start > 0 && !best_count > 0) || (!best_start = 0 && !best_count > !tck_taps / 4) then !best_start else 0 - 1
let write_leveling_scan loops show =
  let wdly = delays - !tck_taps / 4 in
  write_leveling_on (); cdelay 100;
  for m = 0 to modules - 1 do
    if show then begin dd_puts "  m"; dd_dec m; dd_puts ": |" end;
    leveling_action m write_rst_delay; cdelay 100;
    for j = 0 to wdly - 1 do
      let t = write_leveling_sample m loops in
      dd_set taps_scan j t;
      if show then dd_puts (if t then "1" else "0");
      leveling_action m write_inc_delay; cdelay 100
    done;
    if show then dd_puts "|";
    let d = write_leveling_find_delay wdly in
    dd_set dat_delays m d;
    if d >= 0 then begin
      leveling_action m write_rst_delay; cdelay 100;
      for j = 1 to d do leveling_action m write_inc_delay; cdelay 100 done
    end;
    if show then if d < 0 then dd_puts " delay: -\n" else begin dd_puts " delay: "; dd_dec2 d; dd_puts "\n" end
  done;
  write_leveling_off ();
  let ok = ref true in
  for m = 0 to modules - 1 do if dd_get dat_delays m < 0 then ok := false done;
  !ok
let write_leveling () =
  tck_taps := csr_r half_sys8x_taps * 4;
  dd_puts "  tCK equivalent taps: "; dd_dec !tck_taps;
  dd_puts "\n  Cmd/Clk scan (0-"; dd_dec (!tck_taps / 2); dd_puts ")\n  |";
  (* the error is in 256ths of a tap; 2^29 stands for "none yet".  With 32 taps the C makes one pass, a tap at a time *)
  let best_error = ref 0x1FFFFFFF and best_count = ref 0 and best_cdly = ref (0 - 1) in
  rst_clock_delay ();
  for cdly = 0 to !tck_taps / 2 - 1 do
    while !clock_delay < cdly do inc_clock_delay () done;
    let ok = write_leveling_scan 8 false in
    let sum = ref 0 and count = ref 0 in
    for m = 0 to modules - 1 do
      let d = dd_get dat_delays m in
      if d >= 0 then begin sum := !sum + d * 256 + !tck_taps * 64; count := !count + 1 end
    done;
    let mean = if !count <> 0 then !sum / !count else 0 in
    let error = delays * 128 - !tck_taps * 32 - mean in
    let error = if error < 0 then 0 - error else error in
    if !count >= !best_count && error < !best_error then begin best_cdly := cdly; best_error := error; best_count := !count end;
    dd_puts (if ok then "1" else "0")
  done;
  dd_puts "| best: "; dd_dec !best_cdly;
  dd_puts "\n  Setting Cmd/Clk delay to "; dd_dec !best_cdly; dd_puts " taps.\n";
  if !best_cdly >= 0 then begin rst_clock_delay (); for i = 1 to !best_cdly do inc_clock_delay () done end;
  dd_puts "  Data scan:\n";
  write_leveling_scan 128 true && !best_cdly >= 0

(* ---- read leveling, and what the write calibrations need of it ---- *)
let read_leveling_scan_module m bitslip show =
  let max_errors = 192 and score = ref 0 in       (* 3 seeds of 64 bits *)
  if show then begin dd_puts "  m"; dd_dec m; dd_puts ", b"; dd_dec2 bitslip; dd_puts ": |" end;
  leveling_action m read_rst_dq_delay;
  for i = 0 to delays - 1 do
    let errors = run_test_pattern m in
    score := !score + (if errors = 0 then max_errors * delays else 0) + (max_errors - errors);
    if show then print_scan_errors errors;
    leveling_action m read_inc_dq_delay
  done;
  if show then dd_puts "| ";
  !score
let set_bitslip m rst inc n = leveling_action m rst; for i = 1 to n do leveling_action m inc done
(* the read bitslip with the best score, chosen and centred; with show it is the C's sdram_read_leveling, without sdram_read_leveling_best_bitslip *)
let read_leveling_module m show =
  let best_bitslip = ref 0 and best_score = ref 0 in
  leveling_action m read_rst_dq_bitslip;
  for b = 0 to bitslips - 1 do
    let score = read_leveling_scan_module m b show in
    leveling_center_module m show false read_rst_dq_delay read_inc_dq_delay;
    if show then dd_puts "\n";
    if score > !best_score then begin best_bitslip := b; best_score := score end;
    if b < bitslips - 1 then leveling_action m read_inc_dq_bitslip
  done;
  if show then begin dd_puts "  best: m"; dd_dec m; dd_puts ", b"; dd_dec2 !best_bitslip; dd_puts " " end;
  set_bitslip m read_rst_dq_bitslip read_inc_dq_bitslip !best_bitslip;
  leveling_center_module m show false read_rst_dq_delay read_inc_dq_delay;
  if show then dd_puts "\n"
let write_latency_calibration () =
  for m = 0 to modules - 1 do
    let best_score = ref 0 and best_bitslip = ref (0 - 1) in
    for half = 0 to bitslips / 2 - 1 do           (* whole clocks: every other bitslip *)
      let b = 2 * half in
      set_bitslip m write_rst_dq_bitslip write_inc_dq_bitslip b;
      leveling_action m read_rst_dq_bitslip;
      let score = ref 0 in
      for i = 0 to bitslips - 1 do
        let s = read_leveling_scan_module m i false in
        if s > !score then score := s;
        if i < bitslips - 1 then leveling_action m read_inc_dq_bitslip
      done;
      if !score > !best_score then begin best_bitslip := b; best_score := !score end
    done;
    dd_puts "m"; dd_dec m; dd_puts ":";
    if !best_bitslip < 0 then dd_puts "-" else dd_dec !best_bitslip;
    dd_puts " ";
    set_bitslip m write_rst_dq_bitslip write_inc_dq_bitslip !best_bitslip
  done;
  dd_puts "\n"
let write_dq_dqs_training () =
  for m = 0 to modules - 1 do
    read_leveling_module m false;
    leveling_center_module m true true write_rst_dq_delay write_inc_dq_delay
  done

let leveling () =
  software_control_on ();
  for m = 0 to modules - 1 do
    leveling_action m write_rst_delay; leveling_action m write_rst_dq_bitslip;
    leveling_action m read_rst_dq_delay; leveling_action m read_rst_dq_bitslip
  done;
  dd_puts "Write leveling:\n"; let _ = write_leveling () in
  dd_puts "Write latency calibration:\n"; write_latency_calibration ();
  dd_puts "Write DQ-DQS training:\n"; write_dq_dqs_training ();
  dd_puts "Read leveling:\n"; for m = 0 to modules - 1 do read_leveling_module m true done;
  software_control_off ()

(* the JEDEC power-up sequence, from the generated sdram_phy.h *)
let init_sequence () =
  csr_w (pi_address 0) 0; csr_w (pi_baddress 0) 0; csr_w dfii_control 0xC; cdelay 50000;     (* release reset *)
  csr_w (pi_address 0) 0; csr_w (pi_baddress 0) 0; csr_w dfii_control 0xE; cdelay 10000;     (* CKE high *)
  mode_register_write 2 0x200;                    (* CWL 5 *)
  mode_register_write 3 0;
  mode_register_write 1 6;
  mode_register_write 0 0x920; cdelay 200;        (* CL 6, BL 8 *)
  csr_w (pi_address 0) 0x400; csr_w (pi_baddress 0) 0; command_px 0 (we lor cs); cdelay 200  (* ZQ calibration *)

let ddr3_init () =
  make_patterns ();
  csr_w phy_rdphase 2; csr_w phy_wrphase 3;
  dd_puts "Initializing SDRAM @0x40000000...\n";
  software_control_on ();
  csr_w phy_rst 1; cdelay 1000; csr_w phy_rst 0; cdelay 1000;
  csr_w init_done 0; csr_w init_error 0;
  init_sequence ();
  leveling ();
  software_control_off ();
  csr_w init_done 1                               (* opens the heap's port; the C tests the memory first, through another one *)
