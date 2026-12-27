module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Boundary values for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vL11_194 : Nat :=
  fastBlock! L 23500 76 1 1 194 39 0

noncomputable def vL11_155 : Nat :=
  fastBlock! L 23500 76 1 1 155 39 vL11_194

noncomputable def vL11_116 : Nat :=
  fastBlock! L 23500 76 1 1 116 39 vL11_155

noncomputable def vL11_77 : Nat :=
  fastBlock! L 23500 76 1 1 77 39 vL11_116

noncomputable def vL11_39 : Nat :=
  fastBlock! L 23500 76 1 1 39 38 vL11_77

noncomputable def vL11_0 : Nat :=
  fastBlock! L 23500 76 1 1 0 39 vL11_39

end Erdos699.Peaks.Eight.Ord0143.P232
