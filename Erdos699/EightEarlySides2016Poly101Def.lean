module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 101
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides2016.P101

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [121,92,73,81,65,54,32,38].getD r 0

def axis (r : Nat) : Nat :=
  [46,32,22,12,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Sides2016.P101
