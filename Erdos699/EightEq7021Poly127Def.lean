module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 127
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord7021.P127

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [151,127,128,122,98,81,70,46].getD r 0

def axis (r : Nat) : Nat :=
  [67,53,40,22,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord7021.P127
