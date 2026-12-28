module

public import Erdos699.EightOrd0162Poly188AR1T2RPart126
public import Erdos699.EightOrd0162Poly188AR1T2RPart63
public import Erdos699.EightOrd0162Poly188AR1T2RPart0

/-!
# Assembly of the blocks for form A, table R, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qR12_0 : Nodes.pack R 11946 47 1 2 0 = vR12_0 :=
  (linkR12_0 (linkR12_63 linkR12_126))

end Erdos699.Peaks.Eight.Ord0162.P188
