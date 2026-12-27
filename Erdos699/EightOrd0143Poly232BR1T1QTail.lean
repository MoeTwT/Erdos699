module

public import Erdos699.EightOrd0143Poly232BR1T1QPart194
public import Erdos699.EightOrd0143Poly232BR1T1QPart155
public import Erdos699.EightOrd0143Poly232BR1T1QPart116

/-!
# Assembly of the blocks for form B, table Q, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ11_116 : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116 :=
  (linkQ11_116 (linkQ11_155 linkQ11_194))

end Erdos699.Peaks.Eight.Ord0143.P232
