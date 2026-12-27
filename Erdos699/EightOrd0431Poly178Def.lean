module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 178
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0431.P178

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [107,100,119,60,48,59,51,44].getD r 0

def axis (r : Nat) : Nat :=
  [40,31,19,0,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord0431.P178
