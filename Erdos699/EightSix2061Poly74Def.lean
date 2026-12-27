module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 74
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061.P74

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [91,83,71,72,57,48,34,35].getD r 0

def axis (r : Nat) : Nat :=
  [40,32,23,13,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Six2061.P74
