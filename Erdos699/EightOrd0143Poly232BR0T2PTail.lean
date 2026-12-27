module

public import Erdos699.EightOrd0143Poly232BR0T2PPart194
public import Erdos699.EightOrd0143Poly232BR0T2PPart155
public import Erdos699.EightOrd0143Poly232BR0T2PPart116

/-!
# Assembly of the blocks for form B, table P, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP02_116 : Nodes.pack (P.drop 116) 23500 78 0 2 0 = vP02_116 :=
  (linkP02_116 (linkP02_155 linkP02_194))

end Erdos699.Peaks.Eight.Ord0143.P232
