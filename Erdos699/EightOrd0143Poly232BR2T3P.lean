module

public import Erdos699.EightOrd0143Poly232BR2T3PPart175
public import Erdos699.EightOrd0143Poly232BR2T3PPart116
public import Erdos699.EightOrd0143Poly232BR2T3PPart58
public import Erdos699.EightOrd0143Poly232BR2T3PPart0

/-!
# Assembly of the blocks for form B, table P, point (2, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP23_0 : Nodes.pack P 23500 52 2 3 0 = vP23_0 :=
  (linkP23_0 (linkP23_58 (linkP23_116 linkP23_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
