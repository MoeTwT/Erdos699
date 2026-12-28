module

public import Erdos699.EightOrd0162Poly188BR3T4PPart126
public import Erdos699.EightOrd0162Poly188BR3T4PPart63
public import Erdos699.EightOrd0162Poly188BR3T4PPart0

/-!
# Assembly of the blocks for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP34_0 : Nodes.pack P 11946 54 3 4 0 = vP34_0 :=
  (linkP34_0 (linkP34_63 linkP34_126))

end Erdos699.Peaks.Eight.Ord0162.P188
