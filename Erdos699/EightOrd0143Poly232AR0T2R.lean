module

public import Erdos699.EightOrd0143Poly232AR0T2RPart77
public import Erdos699.EightOrd0143Poly232AR0T2RPart39
public import Erdos699.EightOrd0143Poly232AR0T2RPart0

/-!
# Assembly of the blocks for form A, table R, point (0, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR02_0 (boundary : Nodes.pack (R.drop 116) 23500 78 0 2 0 = vR02_116) : Nodes.pack R 23500 78 0 2 0 = vR02_0 :=
  (linkR02_0 (linkR02_39 (linkR02_77 boundary)))

end Erdos699.Peaks.Eight.Ord0143.P232
