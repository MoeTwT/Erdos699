module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Boundary values for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vL33_186 : Nat :=
  fastBlock! L 23500 66 3 3 186 47 0

noncomputable def vL33_140 : Nat :=
  fastBlock! L 23500 66 3 3 140 46 vL33_186

noncomputable def vL33_93 : Nat :=
  fastBlock! L 23500 66 3 3 93 47 vL33_140

noncomputable def vL33_47 : Nat :=
  fastBlock! L 23500 66 3 3 47 46 vL33_93

noncomputable def vL33_0 : Nat :=
  fastBlock! L 23500 66 3 3 0 47 vL33_47

end Erdos699.Peaks.Eight.Ord0143.P232
