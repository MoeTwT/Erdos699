module

public import Erdos699.EightContactLinear
public import Erdos699.EightEscapeColumns

/-!
# Auxiliary equations of degree seven for a quintic

Excluding multiples of the leading monomial leaves thirty free
coefficients. Local multipliers add enough unknowns to kill every
Taylor coefficient of degree below 29, 15 or 10 at points of order at
most one, two or three, respectively.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1000000

private theorem contact_dimensions {μ r : ℕ}
    (hcases : (μ = 1 ∧ r = 29) ∨ (μ = 2 ∧ r = 15) ∨ (μ = 3 ∧ r = 10)) :
    r - μ - 1 + μ ≤ r - 1 ∧
    30 + (indices (r - μ - 1)).card < 2^9 ∧
    (200000 + 440 + 9) * (indices (r - 1)).card <
      200000 * (30 + (indices (r - μ - 1)).card) := by
  rw [indices_card, indices_card]
  rcases hcases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

/-- A nonzero integral auxiliary polynomial, supported off the leading
monomial ideal of `F`, with a local relation modulo terms of degree `r`. -/
theorem contact_exists {F : Biv} (sf : Small F) (hf : F.totalDegree = 5)
    (p : Fin 2 → ℤ) (hp : ∀ i, (p i).natAbs ≤ 7) {μ r : ℕ}
    (hcases : (μ = 1 ∧ r = 29) ∨ (μ = 2 ∧ r = 15) ∨ (μ = 3 ∧ r = 10))
    (hμ : ∃ d ∈ (shiftAt p F).support, d 0 + d 1 ≤ μ) :
    ∃ G U : Biv, G ≠ 0 ∧ G.totalDegree ≤ 7 ∧ (∀ d, (G.coeff d).natAbs ≤ 2^200000) ∧
      (∀ d ∈ G.support, ¬ MonomialOrder.degLex.degree F ≤ d) ∧
      ∀ d : Exp2, d 0 + d 1 < r → (shiftAt p G + U * shiftAt p F).coeff d = 0 := by
  let m := MonomialOrder.degLex.degree F
  have hm : m 0 + m 1 = 5 := (lead_sum F).trans hf
  have hcard : (Escape.allowed 7 m).card = 30 := by
    rw [Escape.allowed_card (by decide) hm, indices_card, indices_card]
    decide +kernel
  have hs (d : Exp2) (hd : d ∈ Escape.allowed 7 m) (e : Exp2) :
      ((shiftAt p (monomial d 1)).coeff e).natAbs ≤ 2^440 := by
    have hd' := mem_indices.mp (mem_sdiff.mp hd).1
    exact (translate_monomial_le hp d e).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 7+1) hd').trans (by decide +kernel))
  obtain ⟨hl, hcount, hbits⟩ := contact_dimensions hcases
  obtain ⟨G, U, hg, hsup, hb, he⟩ :=
    contact_of_bits p (Escape.allowed 7 m) (h := 200000) (b := 9) hμ hl hs
      (shift_coeff_le sf p hp) (by rwa [hcard]) (by rwa [hcard])
  refine ⟨G, U, hg, ?_, hb, fun _ hd => Escape.excludes hm (hsup hd), ?_⟩
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (hsup hd)).1
  · intro d hd
    exact he d (by omega)

end Erdos699.Peaks.Eight.Quint
