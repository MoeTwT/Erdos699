module

public import Erdos699.EightOrd0143Poly232BR3T4PPart175
public import Erdos699.EightOrd0143Poly232BR3T4PPart116
public import Erdos699.EightOrd0143Poly232BR3T4PPart58
public import Erdos699.EightOrd0143Poly232BR3T4PPart0

/-!
# Assembly of the blocks for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

theorem qP34_0 : Nodes.pack P 23500 58 3 4 0 = vP34_0 :=
  (linkP34_0 (linkP34_58 (linkP34_116 linkP34_175)))

end Erdos699.Peaks.Eight.Ord0143.P232
