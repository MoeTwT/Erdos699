module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 125
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.P125

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [155,138,125,125,100,83,71,48].getD r 0

def axis (r : Nat) : Nat :=
  [70,55,40,23,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Seven2071.P125
