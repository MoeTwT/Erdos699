module

public import Erdos699.EightOrd0143Poly232BR3T3P
public import Erdos699.EightOrd0143Poly232BR3T3Q

/-!
# Taylor check at (3, 3) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyB33 : Nodes.widePack P 23500 66 3 3 0 = Nodes.widePack Q 23500 66 3 3 0 := by
  exact (Nodes.widePack_eq P 23500 66 3 3 0).trans
    (qP33_0.trans ((show vP33_0 = vQ33_0 from rfl).trans
      (qQ33_0.symm.trans (Nodes.widePack_eq Q 23500 66 3 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
