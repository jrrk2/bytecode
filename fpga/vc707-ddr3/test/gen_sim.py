# the same controller with LiteDRAM's own simulation model of the PHY and the SODIMM in place of the real ones
import sys, os
from litex.build.sim import SimPlatform
from litex.build.generic_platform import *
from litex.soc.integration.builder import Builder
import litedram.gen as g
from litedram import modules, phy
cfg=dict(memtype="DDR3",cpu=None,speedgrade=-2,sdram_module=modules.MT8JTF12864,sdram_module_nb=8,sdram_rank_nb=1,sdram_phy=phy.V7DDRPHY,cmd_latency=0,
  input_clk_freq=100e6,sys_clk_freq=100e6,iodelay_clk_freq=200e6,csr_data_width=32,user_ports={"vm":{"type":"native","data_width":512}})
p=SimPlatform("SIM",io=[]); soc=g.LiteDRAMCore(p,cfg)
b=Builder(soc,output_dir=sys.argv[1],csr_csv=sys.argv[1]+"/csr.csv",compile_software=False,compile_gateware=False)
b.build(build_name="litedram_core",run=False)
