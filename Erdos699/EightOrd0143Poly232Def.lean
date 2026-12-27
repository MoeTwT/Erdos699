module

public import Erdos699.EightSymmetricSigned
public import Erdos699.EightSymmetricBlocks

/-!
# Orders and axis factors for degree 232
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

def m (r : Nat) : Nat :=
  [145,131,156,78,61,77,66,58].getD r 0

def axis (r : Nat) : Nat :=
  [53,40,25,0,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord0143.P232
