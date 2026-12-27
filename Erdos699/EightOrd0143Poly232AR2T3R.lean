module

public import Erdos699.EightOrd0143Poly232AR2T3RPart175
public import Erdos699.EightOrd0143Poly232AR2T3RPart116
public import Erdos699.EightOrd0143Poly232AR2T3RPart58
public import Erdos699.EightOrd0143Poly232AR2T3RPart0

/-!
# Assembly of the blocks for form A, table R, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR23_0 : Nodes.pack R 23500 52 2 3 0 = vR23_0 :=
  (linkR23_0 (linkR23_58 (linkR23_116 linkR23_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
