module

public import Erdos699.EightOrd0162Poly188AR0T3LPart126
public import Erdos699.EightOrd0162Poly188AR0T3LPart63
public import Erdos699.EightOrd0162Poly188AR0T3LPart0

/-!
# Assembly of the blocks for form A, table L, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL03_0 : Nodes.pack L 11946 47 0 3 0 = vL03_0 :=
  (linkL03_0 (linkL03_63 linkL03_126))

end Erdos699.Peaks.Eight.Ord0162.P188
