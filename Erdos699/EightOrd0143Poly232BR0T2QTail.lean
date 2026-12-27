module

public import Erdos699.EightOrd0143Poly232BR0T2QPart194
public import Erdos699.EightOrd0143Poly232BR0T2QPart155
public import Erdos699.EightOrd0143Poly232BR0T2QPart116

/-!
# Assembly of the blocks for form B, table Q, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ02_116 : Nodes.pack (Q.drop 116) 23500 78 0 2 0 = vQ02_116 :=
  (linkQ02_116 (linkQ02_155 linkQ02_194))

end Erdos699.Peaks.Eight.Ord0143.P232
