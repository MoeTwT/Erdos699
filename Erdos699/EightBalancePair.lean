module

public import Erdos699.EightMorePoints
public import Erdos699.EightMoreOverlap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Two light marks on a row of length at least five

The product of the two smallest gcds is bounded by the two-fifths
power of the product of any five. All five divide the same row number.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset Solo ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

theorem smallest_pair {α : Type} {S : Finset α} (f : α → ℕ) (hS : S.card = 5) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ (f p * f q)^5 ≤ (∏ r ∈ S, f r)^2 := by
  classical
  obtain ⟨p,hp,hm⟩ := exists_min_image S f (card_pos.mp (by omega))
  have hc : (S.erase p).card = 4 := by rw [card_erase_of_mem hp,hS]
  obtain ⟨q,hq,hl⟩ := exists_min_image (S.erase p) f (card_pos.mp (by omega))
  refine ⟨p,hp,q,mem_of_mem_erase hq,(mem_erase.mp hq).1.symm,?_⟩
  have hb : f q ^ 4 ≤ ∏ r ∈ S.erase p, f r := by
    rw [← hc, ← prod_const]
    exact prod_le_prod hl
  calc
    _ = (f p)^2 * (f p)^3 * (f q)^5 := by ring
    _ ≤ (f p)^2 * (f q)^3 * (f q)^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (hm q (mem_of_mem_erase hq)) _))
    _ = (f p * (f q)^4)^2 := by ring
    _ ≤ _ := by
      conv_rhs => rw [← mul_prod_erase S f hp]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _

variable {n j : ℕ}

abbrev weight (n j : ℕ) (p : ℕ × ℕ) : ℕ := Nat.gcd (n-p.1) (j-p.2)

private theorem scale {a : ℕ} (ha : 0 < a) (hn : a^500000000 ≤ n) :
    (a^225)^1000000 ≤ n := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right ha (by decide : 225 * 1000000 ≤ 500000000)).trans hn

theorem light_pair (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {t : ℕ} (ht : t < 8)
    (hc : 5 ≤ (rowPoints n j t).card) :
    ∃ p ∈ rowPoints n j t, ∃ q ∈ rowPoints n j t, p ≠ q ∧
      (weight n j p * weight n j q)^1000000 ≤ n^400001 := by
  obtain ⟨S,hs,hc'⟩ := exists_subset_card_eq hc
  obtain ⟨p,hp,q,hq,hne,hprod⟩ := smallest_pair (weight n j) hc'
  refine ⟨p,hs hp,q,hs hq,hne,?_⟩
  have hd : (∏ r ∈ S, weight n j r)^1 ∣ 420^(1*(5*5)) * (n-t) := by
    apply grid_overlap_pow (by omega : 8 ≤ n) (by omega : 8 ≤ j)
      (fun r hr' => point_bounds hij hj hbad _ (rowPoints_subset ht (hs hr'))) hc'.le
    intro r hr'
    rw [pow_one, (mem_rowPoints.mp (hs hr')).1]
    exact Nat.gcd_dvd_left _ _
  rw [pow_one] at hd
  have hn : 0 < n := by omega
  have hb : (∏ r ∈ S, weight n j r) ≤ 2^225 * n :=
    (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (by omega)) hd).trans
      (Nat.mul_le_mul (by decide +kernel) (Nat.sub_le _ _))
  have hk := scale (by decide : 0 < 2) (PeakBoundary.triple_large hij hj hbad hr)
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (Nat.zero_le (n^400001))
  rw [← pow_mul, Nat.mul_comm 1000000, pow_mul]
  refine (Nat.pow_le_pow_left (hprod.trans (Nat.pow_le_pow_left hb 2)) _).trans ?_
  rw [← pow_mul, Nat.mul_comm 2 1000000, pow_mul, mul_pow]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) _).trans ?_
  rw [← pow_succ', ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hn (by decide)

end Erdos699.Peaks.Eight.Quint.Balance
