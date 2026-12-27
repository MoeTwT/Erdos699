module

public import Erdos699.EightOrd0143Poly232AR0T2LTail
public import Erdos699.EightOrd0143Poly232AR0T2L
public import Erdos699.EightOrd0143Poly232AR0T2RTail
public import Erdos699.EightOrd0143Poly232AR0T2R

/-!
# Taylor check at (0, 2) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyA02 : Nodes.widePack L 23500 78 0 2 0 = Nodes.widePack R 23500 78 0 2 0 := by
  exact (Nodes.widePack_eq L 23500 78 0 2 0).trans
    ((qL02_0 qL02_116).trans ((show vL02_0 = vR02_0 from rfl).trans
      ((qR02_0 qR02_116).symm.trans (Nodes.widePack_eq R 23500 78 0 2 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
