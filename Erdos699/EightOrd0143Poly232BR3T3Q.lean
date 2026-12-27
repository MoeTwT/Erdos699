module

public import Erdos699.EightOrd0143Poly232BR3T3QPart186
public import Erdos699.EightOrd0143Poly232BR3T3QPart140
public import Erdos699.EightOrd0143Poly232BR3T3QPart93
public import Erdos699.EightOrd0143Poly232BR3T3QPart47
public import Erdos699.EightOrd0143Poly232BR3T3QPart0

/-!
# Assembly of the blocks for form B, table Q, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ33_0 : Nodes.pack Q 23500 66 3 3 0 = vQ33_0 :=
  (linkQ33_0 (linkQ33_47 (linkQ33_93 (linkQ33_140 linkQ33_186))))

end Erdos699.Peaks.Eight.Ord0143.P232
