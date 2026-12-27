module

public import Erdos699.EightOrd0143Poly232AR3T4RPart175
public import Erdos699.EightOrd0143Poly232AR3T4RPart116
public import Erdos699.EightOrd0143Poly232AR3T4RPart58
public import Erdos699.EightOrd0143Poly232AR3T4RPart0

/-!
# Assembly of the blocks for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR34_0 : Nodes.pack R 23500 58 3 4 0 = vR34_0 :=
  (linkR34_0 (linkR34_58 (linkR34_116 linkR34_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
