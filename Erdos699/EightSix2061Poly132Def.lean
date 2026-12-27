module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 132
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P132

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [121,106,111,108,86,72,52,53].getD r 0

def axis (r : Nat) : Nat :=
  [54,44,34,18,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Six2061.P132
