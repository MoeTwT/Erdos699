module

public import Erdos699.EightOrd0162Poly188AR0T3L
public import Erdos699.EightOrd0162Poly188AR0T3R

/-!
# Taylor check at (0, 3) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyA03 : Nodes.widePack L 11946 47 0 3 0 = Nodes.widePack R 11946 47 0 3 0 := by
  exact (Nodes.widePack_eq L 11946 47 0 3 0).trans
    (qL03_0.trans ((show vL03_0 = vR03_0 from rfl).trans
      (qR03_0.symm.trans (Nodes.widePack_eq R 11946 47 0 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
