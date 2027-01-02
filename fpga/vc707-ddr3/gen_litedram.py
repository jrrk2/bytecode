#!/usr/bin/env python3
"""gen_litedram.py <outdir> : the DDR3 controller and PHY of xc7-bitstream-tools' vc707-litex-romlinux (LiteDRAM, V7DDRPHY, the
VC707's 1 GB MT8JTF12864 SODIMM, 64 bits at 800 MT/s, 100 MHz controller), as one Verilog module with no processor in it:

  clk, clk4x, clk200, rst     the three clocks it needs and a reset; the board's top makes them
  wb_ctrl_*                   its registers, for whoever calibrates it (here io/netboot.ml, through ddr_bridge.v)
  user_port_vm_*              one native port, 512 bits a word; does not answer until the calibration says it is done
  ddram_*                     the SODIMM

and csr.csv, csr.h, sdram_phy.h: the registers' addresses and the power-up sequence, from which gen_ddrinit.py writes the OCaml tables.
"""
import os, sys
from migen import *
from litex.gen import *
from litex.build.generic_platform import *
from litex.build.xilinx import XilinxPlatform
from litex.soc.cores.clock import S7IDELAYCTRL
from litex.soc.integration.builder import Builder
import litedram.gen as g
from litedram import modules, phy

out = sys.argv[1]
cfg = dict(memtype="DDR3", cpu=None, speedgrade=-2, device="xc7vx485t", sdram_module=modules.MT8JTF12864, sdram_module_nb=8,
           sdram_rank_nb=1, sdram_phy=phy.V7DDRPHY, cmd_latency=0, input_clk_freq=200e6, sys_clk_freq=100e6, iodelay_clk_freq=200e6,
           csr_data_width=32, user_ports={"vm": {"type": "native", "data_width": 512}})

class CRG(LiteXModule):                    # clocks come from outside
    def __init__(self, platform, core_config):
        self.rst = Signal()
        self.cd_sys = ClockDomain(); self.cd_sys4x = ClockDomain(reset_less=True); self.cd_iodelay = ClockDomain()
        rst = platform.request("rst")
        self.comb += [self.cd_sys.clk.eq(platform.request("clk")), self.cd_sys4x.clk.eq(platform.request("clk4x")),
                      self.cd_iodelay.clk.eq(platform.request("clk200")), platform.request("pll_locked").eq(1)]
        from migen.genlib.resetsync import AsyncResetSynchronizer
        self.specials += [AsyncResetSynchronizer(self.cd_sys, rst | self.rst), AsyncResetSynchronizer(self.cd_iodelay, rst | self.rst)]
        self.idelayctrl = S7IDELAYCTRL(self.cd_iodelay)
g.LiteDRAMS7DDRPHYCRG = CRG

p = XilinxPlatform("xc7vx485tffg1761-2", io=[], toolchain="vivado")
p.add_extension([("clk4x", 0, Pins(1)), ("clk200", 0, Pins(1))])
if os.environ.get("DQ_BITS"): cfg["sdram_module_nb"] = int(os.environ["DQ_BITS"]) // 8
soc = g.LiteDRAMCore(p, cfg)
b = Builder(soc, output_dir=out, csr_csv=os.path.join(out, "csr.csv"), compile_software=False, compile_gateware=False)
b.build(build_name="litedram_core")
