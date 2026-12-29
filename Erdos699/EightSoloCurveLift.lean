module

public import Erdos699.EightSoloCurveForce
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport

/-!
# Recovering a quartic value from the grid above a large cutoff

The missing prime powers divide the product of the truncated gcds over
the triangular grid. There are only 36 factors, regardless of the number
of different primes producing the same mark.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots PairMass

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1000000

theorem Poly.force_above (P : Poly) {n j b : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hB : b*36+145 ≤ 7191000) (hb : (P.val n j).natAbs ≤ 2^145*n^4)
    (hz : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t →
      2^b < Nat.gcd (n-t) (j-s) → P.val t s = 0) : P.val n j = 0 := by
  let G := fun t s => min (Nat.gcd (n-t) (j-s)) (2^b)
  let M := ∏ t ∈ range 8, ∏ s ∈ range (t+1), G t s
  have hM : M ≤ (2^b)^36 := by
    refine le_trans (prod_le_prod (s:=range 8) (f:=fun t => ∏ s ∈ range (t+1), G t s)
      fun t _ => prod_le_prod fun _ _ => min_le_right _ (2^b)) ?_
    simp only [prod_const, card_range]
    rw [prod_pow_eq_pow_sum]
    exact le_of_eq (congrArg (fun a : ℕ => (2^b)^a)
      (by decide +kernel : ∑ t ∈ range 8, (t+1) = 36))
  have hpos : 0 < M := by
    apply prod_pos
    intro u hu
    have hu' := mem_range.mp hu
    apply prod_pos
    intro s _
    exact lt_min (Nat.gcd_pos_of_pos_left _ (by omega)) (pow_pos (by decide) _)
  have div : (∏ p ∈ primes n, top n 8 p) ∣ M*(P.val n j).natAbs := by
    apply LineCover.charge (Subset.refl _)
    intro p hp
    obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hp
    have hg := Nat.dvd_gcd hn hy
    by_cases hl : 2^b < Nat.gcd (n-n%p) (j-j%p)
    · have hd := P.grid_dvd (by omega : n%p ≤ n) (by omega : j%p ≤ j)
      rw [hz _ ht _ (by omega) hl,sub_zero] at hd
      exact dvd_mul_of_dvd_right (hg.trans (Int.natAbs_dvd_natAbs.mpr hd)) _
    have hG : top n 8 p ∣ G (n%p) (j%p) := by
      rw [show G (n%p) (j%p) = _ from min_eq_left (le_of_not_gt hl)]
      exact hg
    exact dvd_mul_of_dvd_left ((hG.trans
      (dvd_prod_of_mem (G (n%p)) (mem_range.mpr (by omega)))).trans
      (dvd_prod_of_mem (fun t => ∏ s ∈ range (t+1), G t s) (mem_range.mpr ht))) _
  by_contra hne
  have hbudget : (M*2^145)^1000000 ≤ n^71910 := by
    apply GridSupport.scale_bound (b:=b*36+145) (by decide : 0 < 2) _
      (large hij hj hbad) (by omega)
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ hM
  apply (LineCover.high_with hij hj hbad hbudget).not_ge
  apply (Nat.le_of_dvd (Nat.mul_pos hpos (Int.natAbs_pos.mpr hne)) div).trans
  rw [Nat.mul_assoc]
  have hn : 0 < n := by omega
  have h4 : n^4 ≤ (16*n)^5 := (Nat.pow_le_pow_right hn (by decide : 4 ≤ 5)).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide : 0 < 16)) _)
  exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ h4))

end Erdos699.Peaks.Eight.Quartic025
