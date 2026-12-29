module

public import Erdos699.EightGeoOrders
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# No quadruple point on the decic

Give a septic a triple zero at one mark and double zeros at four others.
Together with the seventeen simple zeros this costs thirty-five conditions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ}

theorem septic (hf : Prime F) (hd : 8 ≤ F.totalDegree) (hp : P.card = 22)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    {S : Finset GridPt} (hS : S ⊆ P) (hc : S.card = 5) {r : GridPt} (hr : r ∈ S) :
    (∑ p ∈ P, μ p) + (∑ p ∈ S, μ p) + μ r ≤ F.totalDegree * 7 := by
  let k := fun p => if p = r then 3 else if p ∈ S then 2 else 1
  have cost : (∑ p ∈ P, k p * (k p + 1) / 2) < (7+1)*(7+2)/2 := by
    have eq : ∀ p, k p * (k p + 1) / 2 =
        1 + (if p ∈ S then 2 else 0) + (if p = r then 3 else 0) := by
      intro p
      unfold k
      split_ifs with h hs
      · decide
      · subst p; contradiction
      · decide
      · decide
    simp only [eq,sum_add_distrib,sum_ite_eq',ite_eq_left (hS hr)]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,hp,hc]
    decide
  have value : (∑ p ∈ P, μ p * k p) = (∑ p ∈ P, μ p) + (∑ p ∈ S, μ p) + μ r := by
    have eq : ∀ p, μ p * k p =
        μ p + (if p ∈ S then μ p else 0) + (if p = r then μ p else 0) := by
      intro p
      unfold k
      split_ifs with h hs
      · omega
      · subst p; contradiction
      · omega
      · omega
    simp only [eq,sum_add_distrib,sum_ite_eq',ite_eq_left (hS hr)]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hS]
  rw [← value]
  exact auxiliary hf hm k (by omega : 7 < F.totalDegree) cost

theorem ten_upper (hf : Prime F) (hd : F.totalDegree = 10) (hp : P.card = 22)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : 51 ≤ ∑ p ∈ P, μ p) : ∀ p ∈ P, μ p ≤ 3 := by
  intro r hr
  by_contra! h
  let U := P.filter fun p => 3 ≤ μ p
  have hu : U ⊆ P := filter_subset _ _
  have hur : r ∈ U := mem_filter.mpr ⟨hr,h.le⟩
  by_cases hu' : U.card ≤ 5
  · obtain ⟨S,hsu,hsp,hc⟩ := exists_subsuperset_card_eq hu hu' (by omega)
    have hb := septic hf (by omega) hp hm hsp hc (hsu hur)
    have hl : (∑ p ∈ P \ S, μ p) ≤ ∑ _p ∈ P \ S, 2 := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hn⟩ := mem_sdiff.mp h
      exact Nat.le_of_not_gt fun h => hn (hsu (mem_filter.mpr ⟨hp,h⟩))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset hsp,hp,hc] at hl
    have he := sum_sdiff (f:=μ) hsp
    omega
  obtain ⟨S,hrs,hsu,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hur)
    (by rw [card_singleton]; decide : ({r} : Finset GridPt).card ≤ 5) (by omega)
  have hrs' := singleton_subset_iff.mp hrs
  have hb := septic hf (by omega) hp hm (hsu.trans hu) hc hrs'
  have hl : (∑ _p ∈ S.erase r, 3) ≤ ∑ p ∈ S.erase r, μ p :=
    sum_le_sum fun _ h => (mem_filter.mp (hsu (mem_of_mem_erase h))).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hrs',hc] at hl
  have he := sum_erase_add _ μ hrs'
  omega

end Erdos699.Peaks.Eight.Quint.Geo
