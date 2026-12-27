module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Boundary values for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vQ33_186 : Nat :=
  fastBlock! Q 23500 66 3 3 186 47 0

noncomputable def vQ33_140 : Nat :=
  fastBlock! Q 23500 66 3 3 140 46 vQ33_186

noncomputable def vQ33_93 : Nat :=
  fastBlock! Q 23500 66 3 3 93 47 vQ33_140

noncomputable def vQ33_47 : Nat :=
  fastBlock! Q 23500 66 3 3 47 46 vQ33_93

noncomputable def vQ33_0 : Nat :=
  fastBlock! Q 23500 66 3 3 0 47 vQ33_47

end Erdos699.Peaks.Eight.Ord0143.P232
