module

public import Erdos699.EightOrd0143Poly232BR3T3PPart186
public import Erdos699.EightOrd0143Poly232BR3T3PPart140
public import Erdos699.EightOrd0143Poly232BR3T3PPart93
public import Erdos699.EightOrd0143Poly232BR3T3PPart47
public import Erdos699.EightOrd0143Poly232BR3T3PPart0

/-!
# Assembly of the blocks for form B, table P, point (3, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP33_0 : Nodes.pack P 23500 66 3 3 0 = vP33_0 :=
  (linkP33_0 (linkP33_47 (linkP33_93 (linkP33_140 linkP33_186))))

end Erdos699.Peaks.Eight.Ord0143.P232
