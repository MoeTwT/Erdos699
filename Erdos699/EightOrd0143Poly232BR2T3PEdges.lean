module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Boundary values for form B, table P, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vP23_175 : Nat :=
  fastBlock! P 23500 52 2 3 175 58 0

noncomputable def vP23_116 : Nat :=
  fastBlock! P 23500 52 2 3 116 59 vP23_175

noncomputable def vP23_58 : Nat :=
  fastBlock! P 23500 52 2 3 58 58 vP23_116

noncomputable def vP23_0 : Nat :=
  fastBlock! P 23500 52 2 3 0 58 vP23_58

end Erdos699.Peaks.Eight.Ord0143.P232
