module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 136
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602.P136

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [165,125,111,114,92,76,46,54].getD r 0

def axis (r : Nat) : Nat :=
  [65,46,33,17,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Sides1602.P136
