/* LiteX's own sdram.c and accessors.c, natively, on the same bus */
#define CSR_ACCESSORS_DEFINED
#include <stdint.h>
#define MMPTR(a) (*((volatile uint32_t *)(a)))
#define CONFIG_CPU_NOP "nop"
#define CONFIG_BIOS_NO_DELAYS
#define SDRAM_TEST_DISABLE
#define MAIN_RAM_BASE 0x40000000L
#define MAIN_RAM_BASE_VA 0x40000000L
void bus_write(unsigned long v, unsigned long a); unsigned long bus_read(unsigned long a); void bus_done(void);
static inline void csr_write_simple(unsigned long v, unsigned long a) { bus_write(v,a); }
static inline unsigned long csr_read_simple(unsigned long a) { return bus_read(a); }
#include "accessors.c"
#undef printf
#include "sdram.c"
int main(void) { setvbuf(stdout,0,_IOFBF,1<<16); sdram_init(); fflush(stdout); bus_done(); return 0; }
