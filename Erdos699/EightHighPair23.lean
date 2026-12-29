module

public import Erdos699.EightHighPairCut
public import Erdos699.EightHighPairRank
public import Erdos699.EightHighPair23Real
public import Erdos699.EightNeighborPermute
public import Erdos699.EightOrd0162Rank23s42Rank
public import Erdos699.EightHeightLarge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A second use of the factorial estimate with orders 2042, 3896, 4062

Exchange the orders at 8 and 9. For 5102 the larger row bound allows the
same entropy estimate to be used with a smaller fee. The new tangent
estimate is for H = 17388.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.HighPair
open Nine FourPoint Next25.Rounded.HighPair23Real

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2000000000
set_option Elab.async false

private theorem rank23 : PairRank 2042 0 4062 3896 286 43845 137139 := by
  have hr : PairRank 2042 0 3896 4062 286 43845 137139 :=
    pairRank_of_later_floor (F:=104) Ord0162Rank23s42Floor.entropy (by decide)
      Ord0162Rank23s42Floor.all_powers (by decide) (by decide) (by decide +kernel) (by decide)
  intro R A hR ha hw
  apply hr hR ha
  intro s hs
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_)) (hw s hs)
  apply Nat.pow_le_pow_right (hs p hp).1.pos
  let e := Equiv.swap (2 : Fin 4) 3
  have he : ![2042*R,0*R,3896*R,4062*R] = ![2042*R,0*R,4062*R,3896*R] ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact Neighbors.best_permute _ _ _ e

theorem price23 {n : ℕ} {w : Quad} (hn : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) :
    319180000000 ≤ pairPrice 6104 5938 0 286 17388 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),2,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_large (t:=2) (C₀:=31918) (A:=105221) (B:=137139)
    (m₀:=2042) (m₁:=0) (m₂:=4062) (m₃:=3896) (k:=286) (h:=17388) (r:=43845)
    (q:=q) (ρ:=r) rank23 arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hn hin
  norm_num at hp
  exact hp

theorem corner23 {n : ℕ} {w : Quad} {a b : ℕ} (hn : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w)
    (h : pairPrice 6104 5938 0 286 17388 a b 0 < 319180000000) :
    (levels n).a < a ∨ (levels n).b < b := by
  by_contra! he
  exact (not_lt_of_ge (le_trans (price23 hn hin)
    (pairPrice_anti (by decide) he.1 he.2 (Nat.zero_le _)))) h

theorem corner5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    ((levels n).a < 717948 ∨ (levels n).b ≤ 700345) ∧
    ((levels n).a < 720000 ∨ (levels n).b ≤ 699870) := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr))
  exact ⟨(corner23 (a:=717948) (b:=700346) hn hin (by decide +kernel)).imp_right
    Nat.le_of_lt_succ, (corner23 (a:=720000) (b:=699871) hn hin (by decide +kernel)).imp_right
    Nat.le_of_lt_succ⟩

end Erdos699.Peaks.Eight.Hk.HighPair
