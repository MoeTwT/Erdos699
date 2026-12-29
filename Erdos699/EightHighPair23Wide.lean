module

public import Erdos699.EightHighPairCut
public import Erdos699.EightHighPairRank
public import Erdos699.EightHighPair23WideReal
public import Erdos699.EightNeighborPermute
public import Erdos699.EightNext25Rank27eRank
public import Erdos699.EightHeightLarge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# An additional 2 and 3 estimate at large powers of two

Reuse the factorial estimate for the fifth 2 and 7 pair. Its inactive
pole is moved from 9 to 7.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.HighPair
open Nine FourPoint Next25.Rounded.HighPair23WideReal

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2000000000
set_option Elab.async false

private theorem rank23Wide : PairRank 2206 0 4107 3687 545 46431 102762 := by
  have hr : PairRank 2206 3687 4107 0 545 46431 102762 :=
    pairRank_of_later_floor (F:=101) Next25Rank27eFloor.entropy (by decide)
      Next25Rank27eFloor.all_powers (by decide) (by decide) (by decide +kernel) (by decide)
  intro R A hR ha hw
  apply hr hR ha
  intro s hs
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_)) (hw s hs)
  apply Nat.pow_le_pow_right (hs p hp).1.pos
  let e := Equiv.swap (1 : Fin 4) 3
  have he : ![2206*R,3687*R,4107*R,0*R] = ![2206*R,0*R,4107*R,3687*R] ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact Neighbors.best_permute _ _ _ e

theorem price23Wide {n : ℕ} {w : Quad} (hn : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) :
    553170000000 ≤ pairPrice 6313 5893 0 545 16420 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_large (t:=2) (C₀:=55317) (A:=47445) (B:=102762)
    (m₀:=2206) (m₁:=0) (m₂:=4107) (m₃:=3687) (k:=545) (h:=16420) (r:=46431)
    (q:=q) (ρ:=r) rank23Wide arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hn hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.HighPair
