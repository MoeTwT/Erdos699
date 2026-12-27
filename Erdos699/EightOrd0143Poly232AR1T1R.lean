module

public import Erdos699.EightOrd0143Poly232AR1T1RPart77
public import Erdos699.EightOrd0143Poly232AR1T1RPart39
public import Erdos699.EightOrd0143Poly232AR1T1RPart0

/-!
# Assembly of the blocks for form A, table R, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR11_0 (boundary : Nodes.pack (R.drop 116) 23500 76 1 1 0 = vR11_116) : Nodes.pack R 23500 76 1 1 0 = vR11_0 :=
  (linkR11_0 (linkR11_39 (linkR11_77 boundary)))

end Erdos699.Peaks.Eight.Ord0143.P232
