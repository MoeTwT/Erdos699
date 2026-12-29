module

public import Erdos699.EightThirteenRoot
public import Erdos699.EightGeoSignedTwenty
import all Erdos699.EightMoreSingle
import all Erdos699.Eight025FullCaps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Lower estimates for occupied rows with any number of strong marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Slots Nine Solo ShortSpan Residual Quartic025 TwentyThree

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

variable {n j t p : ℕ}

theorem occupied_low (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hp : p ∈ Erdos699.Peaks.indices 8) (hslot : slot n p = t) :
    999990 ≤ low 9 1000000 n p + massOf (score n j) (rowPoints n j t) +
      2000*(t+1-(rowPoints n j t).card) := by
  have ht : t < 8 := hslot ▸ slot_lt n p
  have hw : Three.placement (Quad.pack (slot n)) := by rw [slot_pack hij hj hbad]; exact hr
  have hpeak (q : ℕ) (hq : q ∈ Erdos699.Peaks.indices 8) (he : slot n q = t) :
      top n 8 q ∣ top n 9 p := by
    obtain rfl := Quartic025.distinct hw hp hq (hslot.trans he.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 9) hs)
  let g := fun s => Nat.gcd (n-t) (j-s)
  let Z := ∏ u ∈ marks n j t, g u
  have hZ : 0 < Z := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hP : 0 < top n 9 p := pow_pos (mem_filter.mp hp).2.pos _
  have hd : n-t ≤ 420 * top n 9 p * Z :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hP) hZ)
      (marks_product_dvd hij hj hbad ht hpeak)
  have hd' : n ≤ 840 * top n 9 p * Z := by
    rw [show 840 = 2*420 by decide, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact (show n ≤ 2*(n-t) by omega).trans (Nat.mul_le_mul_left _ hd)
  let S := strongMarks n j t
  let W := (marks n j t).filter fun s => ¬n^1997 < (g s)^1000000
  have hc : S.card + W.card ≤ t+1 := by
    have hs : marks n j t ⊆ range (t+1) := fun _ hm =>
      mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht hm))
    apply le_trans _ ((card_le_card hs).trans (card_range (t+1)).le)
    exact (card_filter_add_card_filter_not (s:=marks n j t)
      (fun s => n^1997 < (g s)^1000000)).le
  have weak : (∏ s ∈ W, g s)^1000000 ≤ n^(1997*W.card) := by
    rw [← prod_pow,pow_mul,← prod_const]
    exact prod_le_prod fun _ hs => le_of_not_gt (mem_filter.mp hs).2
  have strong : (∏ s ∈ S, g s)^1000000 ≤
      n^((∑ s ∈ S, score n j (t,s)) + S.card) := by
    rw [← prod_pow,← show ∑ _s ∈ S, 1 = S.card by simp,← sum_add_distrib,← prod_pow_eq_pow_sum]
    exact prod_le_prod fun _ _ => (Nat.lt_pow_succ_log_self (by omega : 1 < n) _).le
  have he : Z = (∏ s ∈ S, g s) * (∏ s ∈ W, g s) :=
    (prod_filter_mul_prod_filter_not (marks n j t) (fun s => n^1997 < (g s)^1000000) g).symm
  have h := singleton_cap (by decide : 0 < 2) (by decide) (large hij hj hbad) (by omega)
    (t:=0) hd' (show Z^1000000 ≤ n^(((∑ s ∈ S, score n j (t,s))+S.card+1997*W.card)+1997*0)
      by rw [he,mul_pow, Nat.mul_zero,add_zero,pow_add _ _ (1997*W.card)]
         exact Nat.mul_le_mul strong weak)
  rw [massOf,rowPoints_sum,rowPoints_card]
  change 999990 ≤ _ + (∑ s ∈ S, score n j (t,s)) + 2000*(t+1-S.card)
  clear * - h hc ht
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFour
