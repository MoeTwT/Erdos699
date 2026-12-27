module

public import Erdos699.EightOrd0143Poly232AR3T3LPart186
public import Erdos699.EightOrd0143Poly232AR3T3LPart140
public import Erdos699.EightOrd0143Poly232AR3T3LPart93
public import Erdos699.EightOrd0143Poly232AR3T3LPart47
public import Erdos699.EightOrd0143Poly232AR3T3LPart0

/-!
# Assembly of the blocks for form A, table L, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL33_0 : Nodes.pack L 23500 66 3 3 0 = vL33_0 :=
  (linkL33_0 (linkL33_47 (linkL33_93 (linkL33_140 linkL33_186))))

end Erdos699.Peaks.Eight.Ord0143.P232
