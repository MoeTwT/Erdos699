module

public import Erdos699.EightOrd0143Poly232BR0T2PTail
public import Erdos699.EightOrd0143Poly232BR0T2P
public import Erdos699.EightOrd0143Poly232BR0T2QTail
public import Erdos699.EightOrd0143Poly232BR0T2Q

/-!
# Taylor check at (0, 2) for form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyB02 : Nodes.widePack P 23500 78 0 2 0 = Nodes.widePack Q 23500 78 0 2 0 := by
  exact (Nodes.widePack_eq P 23500 78 0 2 0).trans
    ((qP02_0 qP02_116).trans ((show vP02_0 = vQ02_0 from rfl).trans
      ((qQ02_0 qQ02_116).symm.trans (Nodes.widePack_eq Q 23500 78 0 2 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
