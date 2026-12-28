module

public import Erdos699.EightOrd0162Poly188AR3T4LPart126
public import Erdos699.EightOrd0162Poly188AR3T4LPart63
public import Erdos699.EightOrd0162Poly188AR3T4LPart0

/-!
# Assembly of the blocks for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL34_0 : Nodes.pack L 11946 54 3 4 0 = vL34_0 :=
  (linkL34_0 (linkL34_63 linkL34_126))

end Erdos699.Peaks.Eight.Ord0162.P188
