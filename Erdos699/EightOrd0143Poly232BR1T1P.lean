module

public import Erdos699.EightOrd0143Poly232BR1T1PPart77
public import Erdos699.EightOrd0143Poly232BR1T1PPart39
public import Erdos699.EightOrd0143Poly232BR1T1PPart0

/-!
# Assembly of the blocks for form B, table P, point (1, 1)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP11_0 (boundary : Nodes.pack (P.drop 116) 23500 76 1 1 0 = vP11_116) : Nodes.pack P 23500 76 1 1 0 = vP11_0 :=
  (linkP11_0 (linkP11_39 (linkP11_77 boundary)))

end Erdos699.Peaks.Eight.Ord0143.P232
