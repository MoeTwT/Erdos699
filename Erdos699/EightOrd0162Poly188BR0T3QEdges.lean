module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0162Poly188BData

/-!
# Boundary values for form B, table Q, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

noncomputable def vQ03_126 : Nat :=
  fastBlock! Q 11946 47 0 3 126 63 0

noncomputable def vQ03_63 : Nat :=
  fastBlock! Q 11946 47 0 3 63 63 vQ03_126

noncomputable def vQ03_0 : Nat :=
  fastBlock! Q 11946 47 0 3 0 63 vQ03_63

end Erdos699.Peaks.Eight.Ord0162.P188
