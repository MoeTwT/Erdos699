module

public import Erdos699.EightOrd0143Poly232BR2T3QPart175
public import Erdos699.EightOrd0143Poly232BR2T3QPart116
public import Erdos699.EightOrd0143Poly232BR2T3QPart58
public import Erdos699.EightOrd0143Poly232BR2T3QPart0

/-!
# Assembly of the blocks for form B, table Q, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ23_0 : Nodes.pack Q 23500 52 2 3 0 = vQ23_0 :=
  (linkQ23_0 (linkQ23_58 (linkQ23_116 linkQ23_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
