module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Boundary values for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vP11_194 : Nat :=
  fastBlock! P 23500 76 1 1 194 39 0

noncomputable def vP11_155 : Nat :=
  fastBlock! P 23500 76 1 1 155 39 vP11_194

noncomputable def vP11_116 : Nat :=
  fastBlock! P 23500 76 1 1 116 39 vP11_155

noncomputable def vP11_77 : Nat :=
  fastBlock! P 23500 76 1 1 77 39 vP11_116

noncomputable def vP11_39 : Nat :=
  fastBlock! P 23500 76 1 1 39 38 vP11_77

noncomputable def vP11_0 : Nat :=
  fastBlock! P 23500 76 1 1 0 39 vP11_39

end Erdos699.Peaks.Eight.Ord0143.P232
