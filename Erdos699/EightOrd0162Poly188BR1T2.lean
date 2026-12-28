module

public import Erdos699.EightOrd0162Poly188BR1T2P
public import Erdos699.EightOrd0162Poly188BR1T2Q

/-!
# Taylor check at (1, 2) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyB12 : Nodes.widePack P 11946 47 1 2 0 = Nodes.widePack Q 11946 47 1 2 0 := by
  exact (Nodes.widePack_eq P 11946 47 1 2 0).trans
    (qP12_0.trans ((show vP12_0 = vQ12_0 from rfl).trans
      (qQ12_0.symm.trans (Nodes.widePack_eq Q 11946 47 1 2 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
