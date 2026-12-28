module

public import Erdos699.EightOrd0162Poly188BR3T4QPart126
public import Erdos699.EightOrd0162Poly188BR3T4QPart63
public import Erdos699.EightOrd0162Poly188BR3T4QPart0

/-!
# Assembly of the blocks for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ34_0 : Nodes.pack Q 11946 54 3 4 0 = vQ34_0 :=
  (linkQ34_0 (linkQ34_63 linkQ34_126))

end Erdos699.Peaks.Eight.Ord0162.P188
