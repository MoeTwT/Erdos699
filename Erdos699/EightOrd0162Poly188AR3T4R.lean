module

public import Erdos699.EightOrd0162Poly188AR3T4RPart126
public import Erdos699.EightOrd0162Poly188AR3T4RPart63
public import Erdos699.EightOrd0162Poly188AR3T4RPart0

/-!
# Assembly of the blocks for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR34_0 : Nodes.pack R 11946 54 3 4 0 = vR34_0 :=
  (linkR34_0 (linkR34_63 linkR34_126))

end Erdos699.Peaks.Eight.Ord0162.P188
