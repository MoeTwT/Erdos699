module

public import Erdos699.EightOrd0162Poly188AR3T4L
public import Erdos699.EightOrd0162Poly188AR3T4R

/-!
# Taylor check at (3, 4) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyA34 : Nodes.widePack L 11946 54 3 4 0 = Nodes.widePack R 11946 54 3 4 0 := by
  exact (Nodes.widePack_eq L 11946 54 3 4 0).trans
    (qL34_0.trans ((show vL34_0 = vR34_0 from rfl).trans
      (qR34_0.symm.trans (Nodes.widePack_eq R 11946 54 3 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
