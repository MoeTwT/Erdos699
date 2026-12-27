module

public import Erdos699.EightOrd0143Poly232AR3T4LPart175
public import Erdos699.EightOrd0143Poly232AR3T4LPart116
public import Erdos699.EightOrd0143Poly232AR3T4LPart58
public import Erdos699.EightOrd0143Poly232AR3T4LPart0

/-!
# Assembly of the blocks for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL34_0 : Nodes.pack L 23500 58 3 4 0 = vL34_0 :=
  (linkL34_0 (linkL34_58 (linkL34_116 linkL34_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
