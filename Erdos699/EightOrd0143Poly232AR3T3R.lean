module

public import Erdos699.EightOrd0143Poly232AR3T3RPart186
public import Erdos699.EightOrd0143Poly232AR3T3RPart140
public import Erdos699.EightOrd0143Poly232AR3T3RPart93
public import Erdos699.EightOrd0143Poly232AR3T3RPart47
public import Erdos699.EightOrd0143Poly232AR3T3RPart0

/-!
# Assembly of the blocks for form A, table R, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR33_0 : Nodes.pack R 23500 66 3 3 0 = vR33_0 :=
  (linkR33_0 (linkR33_47 (linkR33_93 (linkR33_140 linkR33_186))))

end Erdos699.Peaks.Eight.Ord0143.P232
