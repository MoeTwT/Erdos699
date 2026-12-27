module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Boundary values for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vQ02_194 : Nat :=
  fastBlock! Q 23500 78 0 2 194 39 0

noncomputable def vQ02_155 : Nat :=
  fastBlock! Q 23500 78 0 2 155 39 vQ02_194

noncomputable def vQ02_116 : Nat :=
  fastBlock! Q 23500 78 0 2 116 39 vQ02_155

noncomputable def vQ02_77 : Nat :=
  fastBlock! Q 23500 78 0 2 77 39 vQ02_116

noncomputable def vQ02_39 : Nat :=
  fastBlock! Q 23500 78 0 2 39 38 vQ02_77

noncomputable def vQ02_0 : Nat :=
  fastBlock! Q 23500 78 0 2 0 39 vQ02_39

end Erdos699.Peaks.Eight.Ord0143.P232
