module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0162Poly188AData

/-!
# Boundary values for form A, table L, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vL12_126 : Nat :=
  fastBlock! L 11946 47 1 2 126 63 0

noncomputable def vL12_63 : Nat :=
  fastBlock! L 11946 47 1 2 63 63 vL12_126

noncomputable def vL12_0 : Nat :=
  fastBlock! L 11946 47 1 2 0 63 vL12_63

end Erdos699.Peaks.Eight.Ord0162.P188
