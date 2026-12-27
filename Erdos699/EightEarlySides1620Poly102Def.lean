module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 102
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1620.P102

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [129,99,90,91,74,61,39,44].getD r 0

def axis (r : Nat) : Nat :=
  [52,38,28,15,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Sides1620.P102
