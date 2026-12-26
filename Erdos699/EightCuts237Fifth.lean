module

public import Erdos699.EightCuts237FifthA
public import Erdos699.EightCuts237FifthB
public import Erdos699.EightCuts237FifthC
public import Erdos699.EightCuts237FifthD

/-!
# Combined bounds for the powers of 2, 3 and 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.StrongerFifth
open Nine

set_option exponentiation.threshold 1000000000

def rows : List Cut :=
  StrongerFifthA.rows ++ StrongerFifthB.rows ++ StrongerFifthC.rows ++ StrongerFifthD.rows

private theorem append {A B : List Cut} {x b d : ℕ} (ha : Valid A x b d)
    (hb : Valid B x b d) : Valid (A ++ B) x b d := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d :=
  append (append (append (StrongerFifthA.valid hn hn9)
    (StrongerFifthB.valid hn hn9))
    (StrongerFifthC.valid hn hn9))
    (StrongerFifthD.valid hn hn9)

end Erdos699.Peaks.Eight.Grid.StrongerFifth
