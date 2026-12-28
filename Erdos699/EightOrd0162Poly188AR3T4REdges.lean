module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0162Poly188AData

/-!
# Boundary values for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vR34_126 : Nat :=
  fastBlock! R 11946 54 3 4 126 63 0

noncomputable def vR34_63 : Nat :=
  fastBlock! R 11946 54 3 4 63 63 vR34_126

noncomputable def vR34_0 : Nat :=
  fastBlock! R 11946 54 3 4 0 63 vR34_63

end Erdos699.Peaks.Eight.Ord0162.P188
