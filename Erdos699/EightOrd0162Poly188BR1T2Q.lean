module

public import Erdos699.EightOrd0162Poly188BR1T2QPart126
public import Erdos699.EightOrd0162Poly188BR1T2QPart63
public import Erdos699.EightOrd0162Poly188BR1T2QPart0

/-!
# Assembly of the blocks for form B, table Q, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qQ12_0 : Nodes.pack Q 11946 47 1 2 0 = vQ12_0 :=
  (linkQ12_0 (linkQ12_63 linkQ12_126))

end Erdos699.Peaks.Eight.Ord0162.P188
