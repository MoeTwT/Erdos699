module

public import Erdos699.EightOrd0143Poly232BR1T1QPart77
public import Erdos699.EightOrd0143Poly232BR1T1QPart39
public import Erdos699.EightOrd0143Poly232BR1T1QPart0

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

theorem qQ11_0 (boundary : Nodes.pack (Q.drop 116) 23500 76 1 1 0 = vQ11_116) : Nodes.pack Q 23500 76 1 1 0 = vQ11_0 :=
  (linkQ11_0 (linkQ11_39 (linkQ11_77 boundary)))

end Erdos699.Peaks.Eight.Ord0143.P232
