module

public import Erdos699.EightThirteenMass
public import Erdos699.EightThirteenSplit
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Scores on the four outside lines

For a fixed value of s, all the grid gcds divide j-s. For a fixed value
of t-s they divide n-j-(t-s). The overlap estimate allows a loss of
two millionths on either line.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Solo ShortSpan TwentyThree
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2200000

abbrev axisOuter (n j : ℕ) := rowPoints n j 4 ∪ rowPoints n j 6 ∪ rowPoints n j 7
abbrev axisRow (n j t : ℕ) := massOf (score n j) (rowPoints n j t)

namespace Axis

def proj (side : Bool) (p : GridPt) : ℕ := if side then p.1-p.2 else p.2
def charge (w : GridPt → ℕ) (side : Bool) (i : ℕ) (p : GridPt) :=
  if proj side p = i then w p else 0
def four (w : GridPt → ℕ) (p : GridPt) :=
  charge w false 0 p + charge w false 1 p + charge w true 0 p + charge w true 1 p

def edge (side : Bool) (t : ℕ) : GridPt := (t,if side then t else 0)

def pay (n j : ℕ) (w : GridPt → ℕ) (t : ℕ) := massOf w (rowPoints n j t)

theorem split_rows (n j : ℕ) (w : GridPt → ℕ) :
    massOf w (points n j) = pay n j w 0 + pay n j w 1 + pay n j w 2 + pay n j w 3 +
      pay n j w 4 + pay n j w 5 + pay n j w 6 + pay n j w 7 := by
  unfold pay massOf
  rw [points,sum_image,sum_sigma]
  · simp only [rowPoints_sum,sum_range_succ,range_zero,sum_empty,zero_add]
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h₁ : a = c := congrArg Prod.fst he
  have h₂ : b = d := congrArg Prod.snd he
  rw [h₁,h₂]

private theorem scale {a n X : ℕ} (ha : 0 < a) (hn : a^500000000 ≤ n)
    (hX : X ≤ a^576 * n) : X^1000000 ≤ n^1000002 := by
  have h2 : (a^576)^1000000 ≤ n^2 := by
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right ha (by decide : 576*1000000 ≤ 500000000*2)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn _
  refine (Nat.pow_le_pow_left hX _).trans ?_
  rw [mul_pow,show 1000002 = 2+1000000 by decide,pow_add]
  exact Nat.mul_le_mul_right _ h2

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))

include hij hj hbad in
theorem row_bounds {p : GridPt} {t : ℕ} (ht : t < 8) (hp : p ∈ rowPoints n j t) :
    p.1 = t ∧ p.2 ≤ t := by
  obtain ⟨hu,hv⟩ := mem_rowPoints.mp hp
  exact ⟨hu,Quartic025.mark_le hij hj hbad ht (mem_filter.mp hv).1⟩

include hij hj hbad in
theorem edge_full {t : ℕ} (ht : t < 8) (hc : (rowPoints n j t).card = t+1) (side : Bool) :
    edge side t ∈ rowPoints n j t := by
  have hs : strongMarks n j t ⊆ range (t+1) := fun _ h => mem_range.mpr
    (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad ht (mem_filter.mp h).1))
  rw [rowPoints_card] at hc
  have h := eq_of_subset_of_card_le hs ((card_range _).trans hc.symm).le
  rw [mem_rowPoints,h]
  cases side <;> simp [edge]

include hij hj hbad hr

theorem high (side : Bool) (i : ℕ) (hi : i ≤ 1) :
    massOf (charge (score n j) side i) (points n j) ≤ 1000002 := by
  let U := (points n j).filter fun p => proj side p = i
  let X := if side then n-j-i else j-i
  have hx : 0 < X ∧ X ≤ n := by unfold X; split <;> omega
  have hu (p : GridPt) (hp : p ∈ U) : p.1 < 8 ∧ p.2 < 8 :=
    point_bounds hij hj hbad p (mem_filter.mp hp).1
  have hc : U.card ≤ 64 := by
    have hs : U ⊆ range 8 ×ˢ range 8 := fun p hp =>
      mem_product.mpr ⟨mem_range.mpr (hu p hp).1,mem_range.mpr (hu p hp).2⟩
    exact (card_le_card hs).trans (by simp)
  have hd : (∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2)) ∣ 420^U.card * X := by
    have h := weighted_grid_overlap (m:=fun _ => 1) (X:=X) (by omega : 8 ≤ n)
      (by omega : 8 ≤ j) hu (by
        intro p hp
        rw [pow_one]
        have he := (mem_filter.mp hp).2
        obtain ⟨ht,hs⟩ := mem_points.mp (mem_filter.mp hp).1
        have hp' := Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs).1
        cases side
        · change p.2 = i at he
          change _ ∣ j-i
          rw [← he]
          exact Nat.gcd_dvd_right _ _
        · change p.1-p.2 = i at he
          change _ ∣ n-j-i
          rw [show n-j-i = (n-p.1)-(j-p.2) by omega]
          exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    simpa only [pow_one,sum_const,smul_eq_mul,mul_one] using h
  have h1 : (∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2)) ≤ 2^576 * n :=
    (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) hx.1) hd).trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) hc).trans (by decide)) hx.2)
  unfold massOf charge
  rw [← sum_filter]
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp
  refine le_trans (b:=(∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2))^1000000) ?_ ?_
  · rw [← prod_pow,← prod_pow_eq_pow_sum]
    refine prod_le_prod fun p hp => Nat.pow_log_le_self n ?_
    have := (hu p hp).1
    exact (pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)) _).ne'
  exact scale (by decide) (PeakBoundary.triple_large hij hj hbad hr) h1

theorem highFour : massOf (four (score n j)) (points n j) ≤ 4000008 := by
  have h0 := high hij hj hbad hr false 0 (by decide)
  have h1 := high hij hj hbad hr false 1 (by decide)
  have h2 := high hij hj hbad hr true 0 (by decide)
  have h3 := high hij hj hbad hr true 1 (by decide)
  unfold massOf four
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3

end Axis
end Erdos699.Peaks.Eight.Quint.TwentyFour
