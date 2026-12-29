module

public import Erdos699.EightDoubleBox
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Three independent integral equations with double zeros

After selecting a nonzero coefficient in the first equation, omit it in
both later equations. Omit a nonzero coefficient of the second equation
in the last one. The resulting triangular coefficient matrix certifies
linear independence over the integers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem independent_three_of_avoiding (P : Biv → Prop)
    (hex : ∀ T : Finset Exp2, T.card ≤ 2 →
      ∃ F : Biv, F ≠ 0 ∧ P F ∧ ∀ d ∈ T, F.coeff d = 0) :
    ∃ V : Fin 3 → Biv, LinearIndependent ℤ V ∧ ∀ i, P (V i) := by
  obtain ⟨F, hf, pf, _⟩ := hex ∅ (by simp)
  obtain ⟨a, ha⟩ := support_nonempty.mpr hf
  obtain ⟨G, hg, pg, ga⟩ := hex {a} (by simp)
  obtain ⟨b, hb⟩ := support_nonempty.mpr hg
  obtain ⟨H, hh, ph, hz⟩ := hex {a,b} card_le_two
  obtain ⟨c, hc⟩ := support_nonempty.mpr hh
  refine ⟨![F, G, H], ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr ?_
    intro u hu i
    rw [Fin.sum_univ_three] at hu
    change u 0 • F + u 1 • G + u 2 • H = 0 at hu
    have h (d : Exp2) : u 0 * F.coeff d + u 1 * G.coeff d + u 2 * H.coeff d = 0 := by
      have he := congrArg (fun Q : Biv => Q.coeff d) hu
      simp only [AddMonoidAlgebra.coeff_add, add_apply,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at he
      exact he
    have h0 := h a
    rw [ga a (by simp), hz a (by simp), mul_zero, mul_zero, add_zero, add_zero] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_right (mem_support_iff.mp ha)
    have h1 := h b
    rw [h0', zero_mul, zero_add, hz b (by simp), mul_zero, add_zero] at h1
    have h1' := (mul_eq_zero.mp h1).resolve_right (mem_support_iff.mp hb)
    have h2 := h c
    rw [h0', h1', zero_mul, zero_mul, zero_add, zero_add] at h2
    have h2' := (mul_eq_zero.mp h2).resolve_right (mem_support_iff.mp hc)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact h0'
    · exact h1'
    · exact h2'
  · intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact pf
    · exact pg
    · exact ph

theorem double_three {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 21)
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) :
    ∃ V : Fin 3 → Biv, LinearIndependent ℤ V ∧ ∀ i, (V i).totalDegree ≤ 10 ∧
      (∀ d, ((V i).coeff d).natAbs ≤ 2^3000) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < 2 →
        (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] (V i)).coeff d = 0 := by
  apply independent_three_of_avoiding (fun F => F.totalDegree ≤ 10 ∧
    (∀ d, (F.coeff d).natAbs ≤ 2^3000) ∧ ∀ p ∈ S, ∀ d : Exp2, d 0 + d 1 < 2 →
      (shiftAt ![(p.1 : ℤ), (p.2 : ℤ)] F).coeff d = 0)
  intro T ht
  obtain ⟨F, hf, df, bf, ht', hz⟩ := double_exists hs hg ht
  exact ⟨F, hf, ⟨df, bf, hz⟩, ht'⟩

end Erdos699.Peaks.Eight.Quint
