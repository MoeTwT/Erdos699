module

public import Erdos699.EightOrd0162Poly188BR1T2PPart126
public import Erdos699.EightOrd0162Poly188BR1T2PPart63
public import Erdos699.EightOrd0162Poly188BR1T2PPart0

/-!
# Assembly of the blocks for form B, table P, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP12_0 : Nodes.pack P 11946 47 1 2 0 = vP12_0 :=
  (linkP12_0 (linkP12_63 linkP12_126))

end Erdos699.Peaks.Eight.Ord0162.P188
