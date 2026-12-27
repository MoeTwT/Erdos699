module

public import Erdos699.EightOrd0143Poly232AR1T1LPart194
public import Erdos699.EightOrd0143Poly232AR1T1LPart155
public import Erdos699.EightOrd0143Poly232AR1T1LPart116

/-!
# Assembly of the blocks for form A, table L, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL11_116 : Nodes.pack (L.drop 116) 23500 76 1 1 0 = vL11_116 :=
  (linkL11_116 (linkL11_155 linkL11_194))

end Erdos699.Peaks.Eight.Ord0143.P232
