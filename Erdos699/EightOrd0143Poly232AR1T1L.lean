module

public import Erdos699.EightOrd0143Poly232AR1T1LPart77
public import Erdos699.EightOrd0143Poly232AR1T1LPart39
public import Erdos699.EightOrd0143Poly232AR1T1LPart0

/-!
# Assembly of the blocks for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL11_0 (boundary : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116) : Nodes.pack L 23500 76 1 1 0 = vL11_0 :=
  (linkL11_0 (linkL11_39 (linkL11_77 boundary)))

end Erdos699.Peaks.Eight.Ord0143.P232
