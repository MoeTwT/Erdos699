module

public import Erdos699.EightSixLeftBlock0
public import Erdos699.EightSixLeftBlock1
public import Erdos699.EightSixLeftBlock2

@[expose] public section
namespace Erdos699.Peaks.Eight.SixLeft
open Fourteen

def pairs : List Edge := Block0.pairs ++ Block1.pairs ++ Block2.pairs

theorem pairs_verified {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n pairs :=
  (holds_append (holds_append (Block0.pairs_verified hn hn14) (Block1.pairs_verified hn hn14)) (Block2.pairs_verified hn hn14))

end Erdos699.Peaks.Eight.SixLeft
