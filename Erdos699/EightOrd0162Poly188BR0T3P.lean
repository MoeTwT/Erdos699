module

public import Erdos699.EightOrd0162Poly188BR0T3PPart126
public import Erdos699.EightOrd0162Poly188BR0T3PPart63
public import Erdos699.EightOrd0162Poly188BR0T3PPart0

/-!
# Assembly of the blocks for form B, table P, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP03_0 : Nodes.pack P 11946 47 0 3 0 = vP03_0 :=
  (linkP03_0 (linkP03_63 linkP03_126))

end Erdos699.Peaks.Eight.Ord0162.P188
