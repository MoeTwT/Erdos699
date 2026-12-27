module

public import Erdos699.EightOrd0143Poly232AR0T2LPart77
public import Erdos699.EightOrd0143Poly232AR0T2LPart39
public import Erdos699.EightOrd0143Poly232AR0T2LPart0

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

theorem qL02_0 (boundary : Nodes.pack (L.drop 116) 23500 78 0 2 0 = vL02_116) : Nodes.pack L 23500 78 0 2 0 = vL02_0 :=
  (linkL02_0 (linkL02_39 (linkL02_77 boundary)))

end Erdos699.Peaks.Eight.Ord0143.P232
