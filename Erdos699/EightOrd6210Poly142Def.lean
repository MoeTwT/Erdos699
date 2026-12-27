module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 142
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.P142

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [132,131,93,108,86,72,47,53].getD r 0

def axis (r : Nat) : Nat :=
  [56,44,29,16,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord6210.P142
