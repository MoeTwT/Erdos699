module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Boundary values for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vL02_194 : Nat :=
  fastBlock! L 23500 78 0 2 194 39 0

noncomputable def vL02_155 : Nat :=
  fastBlock! L 23500 78 0 2 155 39 vL02_194

noncomputable def vL02_116 : Nat :=
  fastBlock! L 23500 78 0 2 116 39 vL02_155

noncomputable def vL02_77 : Nat :=
  fastBlock! L 23500 78 0 2 77 39 vL02_116

noncomputable def vL02_39 : Nat :=
  fastBlock! L 23500 78 0 2 39 38 vL02_77

noncomputable def vL02_0 : Nat :=
  fastBlock! L 23500 78 0 2 0 39 vL02_39

end Erdos699.Peaks.Eight.Ord0143.P232
