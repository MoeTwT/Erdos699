module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Boundary values for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vL34_175 : Nat :=
  fastBlock! L 23500 58 3 4 175 58 0

noncomputable def vL34_116 : Nat :=
  fastBlock! L 23500 58 3 4 116 59 vL34_175

noncomputable def vL34_58 : Nat :=
  fastBlock! L 23500 58 3 4 58 58 vL34_116

noncomputable def vL34_0 : Nat :=
  fastBlock! L 23500 58 3 4 0 58 vL34_58

end Erdos699.Peaks.Eight.Ord0143.P232
