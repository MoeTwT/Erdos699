module

public import Erdos699.EightSymmetricSigned
public import Erdos699.EightSymmetricBlocks
public import Erdos699.EightSymmetricFast

/-!
# Orders and axis factors for degree 188
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

def m (r : Nat) : Nat :=
  [227,202,170,173,138,115,72,82].getD r 0

def axis (r : Nat) : Nat :=
  [98,74,52,28,0,0,0,0].getD r 0

end Erdos699.Peaks.Eight.Ord0162.P188
