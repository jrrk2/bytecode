import VmProof.Rtl
/-
How the hardware holds what the specification talks about.
-/
namespace Vm

/-- How a value is held in a 36-bit word. -/
def enc : Value → W
  | .int n => (n.setWidth 36 <<< 1) ||| 1#36
  | .block a => Ptr_of_heap_index a
  | .code p => Make_codeptr p

/-- How a heap word is held. -/
def encCell : Cell → W
  | .val v => enc v
  | .hdr size tag => (size ++ 0#8 ++ tag : BitVec 32).setWidth 36
  | .raw w => w.setWidth 36
  | .junk w => w

end Vm
