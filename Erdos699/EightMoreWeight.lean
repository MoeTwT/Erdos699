module

public import Erdos699.EightMoreLoss
public import Erdos699.EightFullQuint
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weight of the occupied rows and of every individual strong mark

The occupied rows have twelve labels, at least four of them strong.
For a configuration of twenty-one strong marks, interpolate on all
but one. The resulting small polynomial cannot vanish at the candidate,
so the omitted mark must supply a substantial part of the product.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem occupied_weight :
    n^1098870 < (∏ t ∈ ({0,1,2,5} : Finset ℕ),
      ∏ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s))^1000000 := by
  let R : Finset ℕ := {0,1,2,5}
  let U : Finset ℕ := {3,4,6,7}
  let A := ∏ t ∈ U, (n-t)
  let B := ∏ t ∈ R, ∏ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s)
  have hw : ∑ t ∈ R, (t+1) ≤ (∑ t ∈ R, (strongMarks n j t).card) + 8 := by
    apply le_trans (b:=(∑ _t ∈ R, 1) + 8) (by decide +kernel)
    exact Nat.add_le_add_right (sum_le_sum fun t ht => strong_one hij hj hbad hr
      (by simp [R] at ht; omega)) _
  have ha : 0 < A := prod_pos fun t ht => by simp [U] at ht; omega
  have hb : 0 < B := prod_pos fun t ht => prod_pos fun _ _ =>
    Nat.gcd_pos_of_pos_left _ (by simp [R] at ht; omega)
  have ho : ∀ t < 8, t ∉ R → n-t ∣ A*B := by
    intro t ht h
    apply dvd_mul_of_dvd_left
    exact dvd_prod_of_mem (fun i => n-i) (by simp [R] at h; simp [U]; omega)
  have hi : ∀ t ∈ R, ∀ s ∈ strongMarks n j t, Nat.gcd (n-t) (j-s) ∣ A*B := by
    intro t ht s hs
    apply dvd_mul_of_dvd_right
    exact (dvd_prod_of_mem (fun u => Nat.gcd (n-t) (j-u)) hs).trans
      (dvd_prod_of_mem (fun v => ∏ u ∈ strongMarks n j v, Nat.gcd (n-v) (j-u)) ht)
  have h := strong_rows_weight hij hj hbad hr (R:=R) (e:=5098870) (by decide)
    hw (by decide) (Nat.mul_pos ha hb) ho hi
  have ha' : A ≤ n^4 := by
    apply le_trans (b:=∏ _t ∈ U, n) (prod_le_prod fun _ _ => Nat.sub_le _ _)
    rw [prod_const, show U.card = 4 by decide]
  rw [mul_pow] at h
  by_contra! hle
  apply h.not_ge
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left ha' _) hle).trans
  rw [← pow_mul, ← pow_add]

omit hij hj hbad hr in
private theorem weight_gap {a g V : ℕ} (ha : 0 < a) (hn : a^500000000 ≤ n)
    (hv : V ≤ a^425 * n^5) (hl : n^5084891 < (g*V)^1000000) :
    n^84890 < g^1000000 := by
  have hc : (a^425)^1000000 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right ha (by decide : 425*1000000 ≤ 500000000)).trans hn
  have hb := Nat.pow_le_pow_left hv 1000000
  rw [mul_pow] at hb hl
  by_contra! h
  apply hl.not_ge
  apply (Nat.mul_le_mul h (hb.trans (Nat.mul_le_mul_right _ hc))).trans
  rw [← pow_mul, ← pow_succ', ← pow_add]

theorem strong_mark_weight (hcount : strongCount n j = 21) {t s : ℕ}
    (ht : t < 8) (hs : s ∈ strongMarks n j t) :
    n^84890 < (Nat.gcd (n-t) (j-s))^1000000 := by
  have hm : (t,s) ∈ points n j := mem_points.mpr ⟨ht,hs⟩
  have hc : ((points n j).erase (t,s)).card ≤ 20 := by
    rw [card_erase_of_mem hm, points_card, hcount]
  obtain ⟨F,hf,sf,hz⟩ := one_more _ hc (fun p hp =>
    point_bounds hij hj hbad p (mem_of_mem_erase hp))
  have hne := no_short_quintic hij hj hbad hr hcount.le F hf sf
  let V := (eval ![(n:ℤ),(j:ℤ)] F).natAbs
  let g := Nat.gcd (n-t) (j-s)
  have hpos : 0 < g*V :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by omega)) (Int.natAbs_pos.mpr hne)
  have hi : ∀ u ∈ range 8, ∀ v ∈ strongMarks n j u, Nat.gcd (n-u) (j-v) ∣ g*V := by
    intro u hu v hv
    have hu' := mem_range.mp hu
    by_cases h : (u,v) = (t,s)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact dvd_mul_right _ _
    have hv' := Quartic025.mark_le hij hj hbad hu' (mem_filter.mp hv).1
    have hdiv := grid_dvd F (by omega : u ≤ n) (by omega : v ≤ j)
    have hzero : eval ![(u:ℤ),(v:ℤ)] F = 0 :=
      hz (u,v) (mem_erase.mpr ⟨h,mem_points.mpr ⟨hu',hv⟩⟩)
    rw [hzero,sub_zero] at hdiv
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hdiv) _
  have hw : ∑ u ∈ range 8, (u+1) ≤ (∑ u ∈ range 8, (strongMarks n j u).card) + 15 := by
    rw [← strongCount,hcount]
    decide +kernel
  have hl := strong_rows_weight hij hj hbad hr (e:=5084891) (Subset.refl _) hw
    (by decide) hpos (fun _ hu h => (h (mem_range.mpr hu)).elim) hi
  exact weight_gap (by decide) (PeakBoundary.triple_large hij hj hbad hr)
    (candidate_bound sf (by omega : 0 < n) (by omega : j ≤ n)) hl

end Erdos699.Peaks.Eight.Quint
