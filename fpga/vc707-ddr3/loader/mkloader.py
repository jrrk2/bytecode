# mkloader.py <netboot.ml> <ddr3.ml> <ddr3_boot.ml> <out.ml>: the loader with the DDR3's calibration in it: the functions before its main program, one call in it
import sys
n,d,b,o=sys.argv[1:]; n=open(n).read(); m="let () =\n  io_write leds 1;\n"; assert n.count(m)==1; c="  uart_putc '\\n';\n  boot_prompt ();\n"; assert n.count(c)==1
open(o,'w').write(n.replace(m,open(d).read()+open(b).read()+"\n"+m).replace(c,"  uart_putc '\\n';\n  ddr3_boot ();\n  boot_prompt ();\n"))
