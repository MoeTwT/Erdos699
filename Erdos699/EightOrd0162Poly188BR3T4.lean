module

public import Erdos699.EightOrd0162Poly188BR3T4P
public import Erdos699.EightOrd0162Poly188BR3T4Q

/-!
# Taylor check at (3, 4) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyB34 : Nodes.widePack P 11946 54 3 4 0 = Nodes.widePack Q 11946 54 3 4 0 := by
  exact (Nodes.widePack_eq P 11946 54 3 4 0).trans
    (qP34_0.trans ((show vP34_0 = vQ34_0 from rfl).trans
      (qQ34_0.symm.trans (Nodes.widePack_eq Q 11946 54 3 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
