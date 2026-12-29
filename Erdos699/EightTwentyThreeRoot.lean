module

public import Erdos699.EightWeightedFifteen
public import Erdos699.EightMorePoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A small equation at twenty-three strong marks

Use triple zeros, except for a double zero at a mark of least gcd.
This lowers the cost from 138 to 135. If H is the product of all
twenty-three gcds, the weighted product raised to 23 is at least H^68.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open Finset MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1200000

def order (a p : GridPt) : ℕ := if p = a then 2 else 3

theorem cost {S : Finset GridPt} {a : GridPt} (ha : a ∈ S) (hc : S.card = 23) :
    (∑ p ∈ S, order a p * (order a p + 1) / 2) = 135 := by
  have h (p) : order a p * (order a p + 1) / 2 + (if p = a then 3 else 0) = 6 := by
    unfold order
    split <;> decide
  have he := sum_congr (s₁:=S) rfl (fun p _ => h p)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left ha,sum_const,smul_eq_mul,hc] at he
  omega

theorem least_mark {S : Finset GridPt} (hc : S.card = 23) (f : GridPt → ℕ)
    (hpos : ∀ p ∈ S, 0 < f p) :
    ∃ a ∈ S, (∏ p ∈ S, f p)^68 ≤ (∏ p ∈ S, f p ^ order a p)^23 := by
  obtain ⟨a,ha,hm⟩ := exists_min_image S f (card_pos.mp (by omega))
  refine ⟨a,ha,?_⟩
  have ht : f a ^ 23 ≤ ∏ p ∈ S, f p := by
    rw [← hc, ← prod_const]
    exact prod_le_prod hm
  have he : (∏ p ∈ S, f p ^ order a p) * f a = (∏ p ∈ S, f p)^3 := by
    have eq (p) : f p ^ order a p * (if p = a then f p else 1) = f p ^ 3 := by
      unfold order
      split <;> simp [pow_succ]
    simpa only [prod_mul_distrib,prod_ite_eq',ha,ite_true,prod_pow] using
      prod_congr (s₁:=S) rfl (fun p _ => eq p)
  apply Nat.le_of_mul_le_mul_right _ (prod_pos hpos)
  rw [← pow_succ]
  calc
    _ = ((∏ p ∈ S, f p)^3)^23 := by rw [← pow_mul]
    _ = _ := by rw [← he,mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ ht

private theorem amplify {n H K : ℕ} (hn : 0 < n) (hw : n^5088885 < H^1000000)
    (hk : H^68 ≤ K^23) : n^(1000000*15+17) < K^1000000 := by
  by_contra! he
  have h := Nat.pow_lt_pow_left hw (show 68 ≠ 0 by decide)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 1000000, pow_mul H] at h
  apply h.not_ge
  refine (Nat.pow_le_pow_left hk 1000000).trans ?_
  rw [← pow_mul, Nat.mul_comm 23, pow_mul]
  refine (Nat.pow_le_pow_left he 23).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hn (by decide)

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j = 23)
include hij hj hbad hr hcount

theorem mass :
    n^5088885 < (∏ p ∈ points n j, Nat.gcd (n-p.1) (j-p.2))^1000000 := by
  have hw : ∑ t ∈ range 8, (t+1) ≤ (∑ t ∈ range 8, (strongMarks n j t).card) + 13 := by
    rw [← strongCount,hcount]
    decide +kernel
  have hp : 0 < ∏ p ∈ points n j, Nat.gcd (n-p.1) (j-p.2) := by
    refine prod_pos fun p h => Nat.gcd_pos_of_pos_left _ ?_
    have h8 := (mem_points.mp h).1
    omega
  apply strong_rows_weight hij hj hbad hr (Subset.refl _) hw (by decide) hp
  · exact fun _ ht h => (h (mem_range.mpr ht)).elim
  exact fun t ht s hs => dvd_prod_of_mem (fun p => Nat.gcd (n-p.1) (j-p.2))
    (mem_points.mpr ⟨mem_range.mp ht,hs⟩ : (t,s) ∈ points n j)

theorem root :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 15 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^7200) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 ∧
      ∃ a ∈ points n j, ∀ p ∈ points n j, ∀ e : Exp2, e 0 + e 1 < order a p →
        (shiftAt (center p) F).coeff e = 0 := by
  have hc := (points_card n j).trans hcount
  obtain ⟨a,ha,hw⟩ := least_mark hc (fun p => Nat.gcd (n-p.1) (j-p.2))
    (fun p h => Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp h).1; omega))
  have hgap := amplify (by omega : 0 < n) (mass hij hj hbad hr hcount) hw
  obtain ⟨F,hf,df,bf,_,hz,he⟩ := weighted15_root_exists (m:=order a) (T:=∅)
    (PeakBoundary.triple_large hij hj hbad hr) (by omega : 8 ≤ j) (by omega : j ≤ n)
    (by decide : 15 ≤ 15) (point_bounds hij hj hbad) (by rw [cost ha hc]; decide) hgap
  exact ⟨F,hf,df,bf,he,a,ha,hz⟩

end Erdos699.Peaks.Eight.Quint.TwentyThree
