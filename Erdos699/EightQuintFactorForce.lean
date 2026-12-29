module

public import Erdos699.EightQuintIndices
public import Erdos699.EightSoloPrimeStrongDefs
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

/-! # Forcing a small quintic through the candidate from the strong marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset Solo

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

/-- The two coordinates are unchanged modulo the grid gcd. -/
theorem grid_dvd (F : Biv) {n j t s : ℕ} (ht : t ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-t) (j-s) : ℕ) : ℤ) ∣
      eval ![(n:ℤ),(j:ℤ)] F - eval ![(t:ℤ),(s:ℤ)] F := by
  let g : ℤ := Nat.gcd (n-t) (j-s)
  have hx : (t : ℤ) ≡ n [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub ht]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hy : (s : ℤ) ≡ j [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  apply Int.modEq_iff_dvd.mp
  induction F using MvPolynomial.induction_on with
  | C z => rw [eval_C, eval_C]
  | add A B ha hb => rw [map_add, map_add]; exact ha.add hb
  | mul_X A i ha =>
    rw [map_mul, map_mul, eval_X, eval_X]
    apply ha.mul
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact hx
    · exact hy

/-- Twenty-one terms with total degree at most five allow five spare bits. -/
theorem candidate_bound {F : Biv} (hf : Small F) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (eval ![(n:ℤ),(j:ℤ)] F).natAbs ≤ 2^425 * n^5 := by
  have hc : F.support.card ≤ 21 := indices_five ▸ Finset.card_le_card (support_le hf.1)
  conv_lhs => rw [as_sum F, map_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ F.support, (2^420 * n^5 : ℕ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := mem_indices.mp (support_le hf.1 hm)
      rw [monomial_fin_two, map_mul, map_mul, eval_C, map_pow, map_pow, eval_X, eval_X,
        Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
      change (F.coeff m).natAbs * n^(m 0) * j^(m 1) ≤ _
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul (hf.2 m) ?_
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hn hm'
    _ = F.support.card * 2^420 * n^5 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
    _ ≤ 2^425 * n^5 := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ hc).trans (by decide +kernel))

open Slots PairMass LineCover in
/-- Weak factors absorb all small gcds. The remaining prime powers divide
the value at the candidate, so that value must vanish. -/
theorem forced_zero {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {F : Biv} (hf : Small F)
    (hz : ∀ t : ℕ, t < 8 → ∀ s ∈ Solo.strongMarks n j t, eval ![(t:ℤ),(s:ℤ)] F = 0) :
    eval ![(n:ℤ),(j:ℤ)] F = 0 := by
  have hdiv : (∏ p ∈ primes n, top n 8 p) ∣
      strongLoss n j * (eval ![(n:ℤ),(j:ℤ)] F).natAbs := by
    apply LineCover.charge (Subset.refl _)
    intro p hm
    obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hm
    have hg := Nat.dvd_gcd hn hy
    by_cases hl : (Nat.gcd (n-n%p) (j-j%p))^1000000 ≤ n^1997
    · exact dvd_mul_of_dvd_left (hg.trans (weak_dvd ht (by omega) hl)) _
    have hmk : j%p ∈ marks n j (n%p) := by
      obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
      exact mem_image.mpr ⟨p,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
    have hd := grid_dvd F (by omega : n%p ≤ n) (by omega : j%p ≤ j)
    rw [hz _ ht _ (mem_filter.mpr ⟨hmk,lt_of_not_ge hl⟩),sub_zero] at hd
    exact dvd_mul_of_dvd_right (hg.trans (Int.natAbs_dvd_natAbs.mpr hd)) _
  have hbudget : (strongLoss n j*2^425)^1000000 ≤ n^71910 := by
    have hc := GridSupport.scale_bound (by decide : 0 < 2) (le_refl ((2:ℕ)^425))
      (large hij hj hbad) (by decide : 425*1000000 ≤ 100000000*5)
    rw [mul_pow]
    refine (Nat.mul_le_mul (strongLoss_le (by omega)) hc).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  by_contra hne
  have hpos : 0 < strongLoss n j * (eval ![(n:ℤ),(j:ℤ)] F).natAbs :=
    Nat.mul_pos (strongLoss_pos (by omega)) (Int.natAbs_pos.mpr hne)
  apply (high_with hij hj hbad hbudget).not_ge
  apply (Nat.le_of_dvd hpos hdiv).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply (candidate_bound hf (by omega : 0 < n) (by omega : j ≤ n)).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide)) _)

end Erdos699.Peaks.Eight.Quint
