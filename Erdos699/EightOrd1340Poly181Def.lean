module

public import Erdos699.EightSigned

/-!
# Orders and axis factors for degree 181
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord1340.P181

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

def m (r : Nat) : Nat :=
  [107,102,122,58,53,61,52,45].getD r 0

def axis (r : Nat) : Nat :=
  [41,32,20,0,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord1340.P181
