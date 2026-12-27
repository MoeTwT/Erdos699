module

public import Erdos699.EightOrd0143Poly232BR1T1PTail
public import Erdos699.EightOrd0143Poly232BR1T1P
public import Erdos699.EightOrd0143Poly232BR1T1QTail
public import Erdos699.EightOrd0143Poly232BR1T1Q

/-!
# Taylor check at (1, 1) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyB11 : Nodes.widePack P 23500 76 1 1 0 = Nodes.widePack Q 23500 76 1 1 0 := by
  exact (Nodes.widePack_eq P 23500 76 1 1 0).trans
    ((qP11_0 qP11_116).trans ((show vP11_0 = vQ11_0 from rfl).trans
      ((qQ11_0 qQ11_116).symm.trans (Nodes.widePack_eq Q 23500 76 1 1 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
