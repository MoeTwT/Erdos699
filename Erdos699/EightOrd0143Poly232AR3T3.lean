module

public import Erdos699.EightOrd0143Poly232AR3T3L
public import Erdos699.EightOrd0143Poly232AR3T3R

/-!
# Taylor check at (3, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyA33 : Nodes.widePack L 23500 66 3 3 0 = Nodes.widePack R 23500 66 3 3 0 := by
  exact (Nodes.widePack_eq L 23500 66 3 3 0).trans
    (qL33_0.trans ((show vL33_0 = vR33_0 from rfl).trans
      (qR33_0.symm.trans (Nodes.widePack_eq R 23500 66 3 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
