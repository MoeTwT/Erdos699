module

public import Erdos699.EightOrd0162Poly188AR1T2LPart126
public import Erdos699.EightOrd0162Poly188AR1T2LPart63
public import Erdos699.EightOrd0162Poly188AR1T2LPart0

/-!
# Assembly of the blocks for form A, table L, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qL12_0 : Nodes.pack L 11946 47 1 2 0 = vL12_0 :=
  (linkL12_0 (linkL12_63 linkL12_126))

end Erdos699.Peaks.Eight.Ord0162.P188
