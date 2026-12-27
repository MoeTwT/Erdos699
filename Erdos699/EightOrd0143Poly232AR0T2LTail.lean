module

public import Erdos699.EightOrd0143Poly232AR0T2LPart194
public import Erdos699.EightOrd0143Poly232AR0T2LPart155
public import Erdos699.EightOrd0143Poly232AR0T2LPart116

/-!
# Assembly of the blocks for form A, table L, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL02_116 : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116 :=
  (linkL02_116 (linkL02_155 linkL02_194))

end Erdos699.Peaks.Eight.Ord0143.P232
