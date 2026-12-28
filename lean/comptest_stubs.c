// The I/O space as plain memory, and address 0x1005 (the UART) as stdout, for comptest.ml.
#include <caml/mlvalues.h>
#include <stdio.h>
static unsigned char mem[0x400000];
value vm_io_read(value a) { long i = Long_val(a); return Val_long(i >= 0 && i < (long)sizeof mem ? mem[i] : 0); }
value vm_io_write(value a, value d) {
  long i = Long_val(a);
  if (i == 0x1005) putchar(Long_val(d)); else if (i >= 0 && i < (long)sizeof mem) mem[i] = Long_val(d);
  return Val_unit;
}
