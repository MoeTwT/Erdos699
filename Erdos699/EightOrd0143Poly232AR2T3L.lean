module

public import Erdos699.EightOrd0143Poly232AR2T3LPart175
public import Erdos699.EightOrd0143Poly232AR2T3LPart116
public import Erdos699.EightOrd0143Poly232AR2T3LPart58
public import Erdos699.EightOrd0143Poly232AR2T3LPart0

/-!
# Assembly of the blocks for form A, table L, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL23_0 : Nodes.pack L 23500 52 2 3 0 = vL23_0 :=
  (linkL23_0 (linkL23_58 (linkL23_116 linkL23_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
