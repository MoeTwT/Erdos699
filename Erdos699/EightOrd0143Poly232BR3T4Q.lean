module

public import Erdos699.EightOrd0143Poly232BR3T4QPart175
public import Erdos699.EightOrd0143Poly232BR3T4QPart116
public import Erdos699.EightOrd0143Poly232BR3T4QPart58
public import Erdos699.EightOrd0143Poly232BR3T4QPart0

/-!
# Assembly of the blocks for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ34_0 : Nodes.pack Q 23500 58 3 4 0 = vQ34_0 :=
  (linkQ34_0 (linkQ34_58 (linkQ34_116 linkQ34_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
