module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 96
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven.P96

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [118,91,80,82,53,54,46,39].getD r 0

def axis (r : Nat) : Nat :=
  [45,34,24,13,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.FlatSeven.P96
