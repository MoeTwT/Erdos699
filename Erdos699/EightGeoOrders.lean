module

public import Erdos699.EightGeoIntegral
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Twenty-two points on a nonic or decic

An octic can pass through all twenty-two points and have double zeros
at any eleven of them. Its forty-four conditions leave one coefficient
free. Intersection with the prime equation bounds the sum of all orders
plus the orders on any such eleven points.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ}

theorem raise_orders (hf : Prime F)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    {b : ℕ} (hb : b < F.totalDegree) {Q : Finset GridPt} (hq : Q ⊆ P)
    (hc : P.card + 2 * Q.card < (b+1)*(b+2)/2) :
    (∑ p ∈ P, μ p) + (∑ p ∈ Q, μ p) ≤ F.totalDegree * b := by
  let k := fun p => if p ∈ Q then 2 else 1
  have cost : (∑ p ∈ P, k p * (k p + 1) / 2) = P.card + 2 * Q.card := by
    have eq : ∀ p, k p * (k p + 1) / 2 = 1 + (if p ∈ Q then 2 else 0) := by
      intro p
      unfold k
      split <;> decide
    simp only [eq,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hq,
      sum_const,smul_eq_mul,mul_one,Nat.mul_comm Q.card]
  have value : (∑ p ∈ P, μ p * k p) = (∑ p ∈ P, μ p) + (∑ p ∈ Q, μ p) := by
    have eq : ∀ p, μ p * k p = μ p + (if p ∈ Q then μ p else 0) := by
      intro p
      unfold k
      split <;> omega
    simp only [eq,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hq]
  rw [← value]
  exact auxiliary hf hm k hb (cost.trans_lt hc)

private theorem defect (hf : Prime F) (hlo : 9 ≤ F.totalDegree) (hp : P.card = 22)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : F.totalDegree*8 < (∑ p ∈ P, μ p) + 33)
    (ht : F.totalDegree*8 + 11 < 2*(∑ p ∈ P, μ p)) :
    2*(∑ p ∈ P, μ p) + (∑ p ∈ P, (2 - μ p)) ≤ F.totalDegree*8 + 22 := by
  have octic (Q : Finset GridPt) (hq : Q ⊆ P) (hc : Q.card = 11) :
      (∑ p ∈ P, μ p) + (∑ p ∈ Q, μ p) ≤ F.totalDegree*8 :=
    raise_orders hf hm (by omega) hq (by rw [hp,hc]; decide)
  have complement (B : Finset GridPt) (hb : B ⊆ P) (hc : B.card = 11) :
      2*(∑ p ∈ P, μ p) ≤ F.totalDegree*8 + (∑ p ∈ B, μ p) := by
    have h := octic (P \ B) sdiff_subset (by rw [card_sdiff_of_subset hb,hp,hc])
    have h' := sum_sdiff (f:=μ) hb
    omega
  let L := P.filter fun p => μ p ≤ 2
  let U := P.filter fun p => μ p < 2
  have hl : L ⊆ P := filter_subset _ _
  have hu : U ⊆ L := fun p h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
  have lo : 11 ≤ L.card := by
    by_contra! h
    obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq (show 11 ≤ (P \ L).card by
      rw [card_sdiff_of_subset hl,hp];omega)
    have hmax := octic Q (hq.trans sdiff_subset) hc
    have hmin : (∑ _p ∈ Q, 3) ≤ ∑ p ∈ Q, μ p := by
      apply sum_le_sum
      intro p hp'
      obtain ⟨ha,hb⟩ := mem_sdiff.mp (hq hp')
      exact Nat.lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨ha,h⟩))
    rw [sum_const,smul_eq_mul,hc] at hmin
    omega
  have hi : U.card ≤ 11 := by
    by_contra! h
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq h.le
    have hmin := complement B (hb.trans (hu.trans hl)) hc
    have hmax : (∑ p ∈ B, μ p) ≤ ∑ _p ∈ B, 1 :=
      sum_le_sum fun _ h => Nat.le_of_lt_succ (mem_filter.mp (hb h)).2
    rw [sum_const,smul_eq_mul,hc] at hmax
    omega
  obtain ⟨B,hu',hl',hc⟩ := exists_subsuperset_card_eq hu hi lo
  have hb := hl'.trans hl
  have hmin := complement B hb hc
  have he : (∑ p ∈ B, μ p) + (∑ p ∈ P, (2-μ p)) = 22 := by
    have hz : (∑ p ∈ P \ B, (2-μ p)) = 0 := by
      apply sum_eq_zero
      intro p h
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun h => hb (hu' (mem_filter.mpr ⟨ha,h⟩)))
    rw [← sum_sdiff (f:=fun p => 2-μ p) hb,hz,zero_add,← sum_add_distrib]
    have ha : (∑ p ∈ B, (μ p + (2-μ p))) = ∑ _p ∈ B, 2 :=
      sum_congr rfl fun _ h => Nat.add_sub_of_le (mem_filter.mp (hl' h)).2
    rw [ha,sum_const,smul_eq_mul,hc]
  omega

theorem ten (hf : Prime F) (hd : F.totalDegree = 10) (hp : P.card = 22)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : 51 ≤ ∑ p ∈ P, μ p) :
    (∑ p ∈ P, μ p) = 51 ∧ ∀ p ∈ P, 2 ≤ μ p := by
  have ht := defect hf (by omega) hp hm (by omega) (by omega)
  refine ⟨by omega,fun p h => ?_⟩
  have hle := single_le_sum (f:=fun p => 2-μ p) (fun _ _ => Nat.zero_le _) h
  omega

theorem nine (hf : Prime F) (hd : F.totalDegree = 9) (hp : P.card = 22)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : 46 ≤ ∑ p ∈ P, μ p) :
    2*(∑ p ∈ P, μ p) + (∑ p ∈ P, (2 - μ p)) ≤ 94 := by
  have ht := defect hf (by omega) hp hm (by omega) (by omega)
  omega

end Erdos699.Peaks.Eight.Quint.Geo
