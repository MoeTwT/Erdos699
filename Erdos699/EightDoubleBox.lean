module

public import Erdos699.EightContactLinear
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Double zeros on twenty-one grid points

The 66 monomials through degree ten allow two prescribed coefficients
to be omitted while retaining more variables than the 63 jet equations.
Each translated monomial has coefficients of magnitude at most 8^10.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option exponentiation.threshold 4000
set_option maxHeartbeats 900000

/-- A bounded decic with double zeros on the specified grid set, avoiding
any two prescribed monomials. -/
theorem double_exists {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 21)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) {T : Finset Exp2} (ht : T.card ≤ 2) :
    ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 10 ∧ (∀ d, (F.coeff d).natAbs ≤ 2^3000) ∧
      (∀ d ∈ T, F.coeff d = 0) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < 2 →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0 := by
  let L := indices 10 \ T
  let v (p : ℕ × ℕ) := ![(p.1 : ℤ), (p.2 : ℤ)]
  have hc : (indices 10).card = 66 := by rw [indices_card]; decide +kernel
  have hl : L.card < 2^7 := (card_le_card (sdiff_subset : L ⊆ indices 10)).trans_lt
    (by rw [hc]; decide)
  have hbits : (3000 + 30 + 7) * (S ×ˢ indices 1).card < 3000 * L.card := by
    have hh : (indices 10).card ≤ L.card + T.card := card_le_card_sdiff_add_card
    rw [card_product, show (indices 1).card = 3 by rw [indices_card]; decide +kernel]
    omega
  let M (d : Exp2) (k : (ℕ × ℕ) × Exp2) := (shiftAt (v k.1) (monomial d 1)).coeff k.2
  have hM (d : Exp2) (hd : d ∈ L) (k) (hk : k ∈ S ×ˢ indices 1) :
      (M d k).natAbs ≤ 2^30 := by
    obtain ⟨hx, hy⟩ := hg k.1 (mem_product.mp hk).1
    have hp (i : Fin 2) : (v k.1 i).natAbs ≤ 7 := by
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> simp [v] <;> omega
    refine (translate_monomial_le hp d k.2).trans ?_
    exact (Nat.pow_le_pow_right (by decide : 0 < 7+1)
      (mem_indices.mp (mem_sdiff.mp hd).1)).trans (by decide +kernel)
  obtain ⟨a, ⟨i, hi, hne⟩, hb, hz⟩ := bounded_dependence L (S ×ˢ indices 1)
    (r := 3000) (H := 30) (b := 7) hl hbits M hM
  refine ⟨multiplier L a, ?_, ?_, ?_, ?_, ?_⟩
  · apply support_nonempty.mp
    refine ⟨i, mem_support_iff.mpr ?_⟩
    rwa [coeff_multiplier, ite_eq_left hi]
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (multiplier_support L a hd)).1
  · intro d
    rw [coeff_multiplier]
    split
    next hd => exact hb d hd
    exact Nat.zero_le _
  · intro d hd
    rw [coeff_multiplier, ite_eq_right (fun h => (mem_sdiff.mp h).2 hd)]
  · intro p hp e he
    change (shiftAt (v p) (multiplier L a)).coeff e = 0
    rw [multiplier, map_sum, coeff_sum]
    refine Eq.trans (sum_congr rfl ?_) (hz (p, e) (mem_product.mpr
      ⟨hp, mem_indices.mpr (show e 0 + e 1 ≤ 1 by omega)⟩))
    intro d _
    have hC (z : ℤ) : shiftAt (v p) (C z) = C z := aeval_C _ _
    change _ = a d * (shiftAt (v p) (monomial d 1)).coeff e
    rw [← coeff_C_mul, ← hC (a d), ← map_mul, C_mul_monomial, mul_one]

end Erdos699.Peaks.Eight.Quint
