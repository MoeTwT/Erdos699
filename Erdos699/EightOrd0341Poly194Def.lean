module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 194
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0341.P194

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [109,111,131,67,53,65,56,49].getD r 0

def axis (r : Nat) : Nat :=
  [44,34,22,0,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord0341.P194
