module

public import Erdos699.EightProjectedCost
import all Erdos699.EightMoreSingle
import all Erdos699.Eight025FullCaps
import all Erdos699.EightSoloPrimeStrongHeavy
import all Erdos699.EightSoloLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Row scores on the actual marked positions

Positions without a mark contribute zero. This preserves the complete row
lower bounds and bounds the contribution of each position outside the
strong support by 2000.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025
open TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

def W (n j t s : ℕ) := if s ∈ marks n j t then score n j (t,s) else 0

theorem W_le (n j t s : ℕ) : W n j t s ≤ score n j (t,s) := by
  unfold W
  split <;> omega

theorem W_eq {n j t s : ℕ} (hs : s ∈ strongMarks n j t) :
    W n j t s = score n j (t,s) := by
  rw [W,ite_eq_left (mem_filter.mp hs).1]

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj in
theorem W_weak {t s : ℕ} (ht : t < 8) (hs : s ∉ strongMarks n j t) :
    W n j t s ≤ 2000 := by
  unfold W
  split
  next hm =>
    have hu : Nat.gcd (n-t) (j-s)^1000000 ≤ n^1997 := by
      exact le_of_not_gt fun h => hs (mem_filter.mpr ⟨hm,h⟩)
    have hp := Nat.pow_log_le_self n (pow_pos
      (Nat.gcd_pos_of_pos_left (j-s) (by omega : 0 < n-t)) 1000000).ne'
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp
      ((hp.trans hu).trans (Nat.pow_le_pow_right (by omega) (by decide : 1997 ≤ 2000)))
  exact Nat.zero_le _

include hij hj hbad in
private theorem marks_score {t : ℕ} (ht : t < 8) :
    (∏ s ∈ marks n j t, Nat.gcd (n-t) (j-s))^1000000 ≤
      n^((∑ s ∈ range (t+1), W n j t s) + 8) := by
  have hs : marks n j t ⊆ range (t+1) :=
    fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hm))
  have hc : (marks n j t).card ≤ 8 :=
    (card_le_card hs).trans ((card_range _).le.trans ht)
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun s => W n j t s)
    hs (fun _ _ _ => Nat.zero_le _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.add_le_add hm hc))
  rw [show (marks n j t).card = ∑ _s ∈ marks n j t, 1 by simp,
    ← sum_add_distrib,← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro s hs'
  rw [W,ite_eq_left hs']
  exact (Nat.lt_pow_succ_log_self (by omega : 1 < n) _).le

include hij hj hbad hr

theorem occupied_marked {p t : ℕ} (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    999990 ≤ low 9 1000000 n p + ∑ s ∈ range (t+1), W n j t s := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by
    rw [slot_pack hij hj hbad]; exact Or.inr (Or.inl hr)
  have hpeak (q : ℕ) (hq : q ∈ Erdos699.Peaks.indices 8) (he : slot n q = t) :
      top n 8 q ∣ top n 9 p := by
    obtain rfl := Quartic025.distinct hw hp hq (hslot.trans he.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  let Z := ∏ u ∈ marks n j t, Nat.gcd (n-t) (j-u)
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  have hq : n ≤ 840 * top n 9 p * Z := by
    rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)
  have hc := singleton_cap (p:=p) (e:=(∑ s ∈ range (t+1), W n j t s) + 8)
    (t:=0) (by decide : 0 < 2) (by decide) (large hij hj hbad) (by omega) hq
    (marks_score hij hj hbad ht)
  clear * - hc
  omega

theorem free_marked {t : ℕ} (ht : t ∈ frees) :
    999990 ≤ ∑ s ∈ range (t+1), W n j t s := by
  have hpl : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  change t ∈ ({3,4,6,7} : Finset ℕ) at ht
  have ht' : t < 8 := by simp at ht; omega
  let g := fun s => Nat.gcd (n-t) (j-s)
  let P := ∏ s ∈ marks n j t, g s
  have hp : 0 < P := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-t ∣ 420*P := by
    apply row_pay hij hj hbad ht' (free hpl ht)
    intro p hp s _ he
    exact dvd_prod_of_mem g (show s ∈ marks n j t from mem_image.mpr ⟨p,hp,he⟩)
  have ha : n ≤ 840*P := by
    have := Nat.le_of_dvd (Nat.mul_pos (by decide) hp) hd
    omega
  have hP : n^999999 < P^1000000 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [← pow_succ']
    apply (Nat.pow_le_pow_left ha 1000000).trans_lt
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right
      (Solo.small (by decide) (by decide : 840 ≤ 2^10) (large hij hj hbad)) (pow_pos hp _)
  have he := (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp
    (hP.trans_le (marks_score hij hj hbad ht'))
  clear * - he
  omega

theorem W_lower {t : ℕ} (ht : t < 8) :
    999990 ≤ loss (levels n) t + ∑ s ∈ range (t+1), W n j t s := by
  by_cases hf : t ∈ frees
  · exact (free_marked hij hj hbad hr hf).trans (Nat.le_add_left _ _)
  have hs := slot_pack hij hj hbad
  rw [hr] at hs
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5 := by
    simp only [frees,mem_insert,mem_singleton] at hf
    omega
  rcases h with rfl|rfl|rfl|rfl
  · exact occupied_marked hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
  · exact occupied_marked hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hs)
  · exact occupied_marked hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hs)
  · exact occupied_marked hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hs)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
