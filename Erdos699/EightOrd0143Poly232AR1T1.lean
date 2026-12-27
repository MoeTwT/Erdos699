module

public import Erdos699.EightOrd0143Poly232AR1T1LTail
public import Erdos699.EightOrd0143Poly232AR1T1L
public import Erdos699.EightOrd0143Poly232AR1T1RTail
public import Erdos699.EightOrd0143Poly232AR1T1R

/-!
# Taylor check at (1, 1) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem verifyA11 : Nodes.widePack L 23500 76 1 1 0 = Nodes.widePack R 23500 76 1 1 0 := by
  exact (Nodes.widePack_eq L 23500 76 1 1 0).trans
    ((qL11_0 qL11_116).trans ((show vL11_0 = vR11_0 from rfl).trans
      ((qR11_0 qR11_116).symm.trans (Nodes.widePack_eq R 23500 76 1 1 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
