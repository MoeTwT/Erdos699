module

public import Erdos699.EightMultiAux
public import Erdos699.EightExtendedEscape
public import Erdos699.EightHighAux
import all Erdos699.EightMultiSize
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Auxiliary curves along prime factors of degree at most 27 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.ExtendedContact
open MvPolynomial Finset Multi

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem shift_bound {F : Biv} {H : ℕ} (hh : 100 ≤ H) (df : F.totalDegree ≤ 27)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^(H-100)) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 7) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^H := by
  have hc : F.support.card ≤ 406 := (card_le_card (support_le df)).trans
    (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hC (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  calc
    _ ≤ ∑ _m ∈ F.support, (2^(H-100) * 8^27 : ℕ) := by
      apply sum_le_sum
      intro m hm
      have he : (monomial m (F.coeff m) : Biv) = C (F.coeff m) * monomial m 1 := by
        rw [C_mul_monomial, mul_one]
      rw [he, map_mul, hC, coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (bf m) ((translate_monomial_le hp m d).trans
        (Nat.pow_le_pow_right (by decide) (mem_indices.mp (support_le df hm))))
    _ = F.support.card * (2^(H-100) * 8^27) := by rw [sum_const, smul_eq_mul]
    _ ≤ 406 * (2^(H-100) * 8^27) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^H := by
      rw [Nat.mul_left_comm]
      apply (Nat.mul_le_mul_left _ (by decide : 406*8^27 ≤ 2^100)).trans
      rw [← pow_add,Nat.sub_add_cancel hh]

theorem space {H : ℕ} {k b : ℕ} {P : Finset GridPt} {F : Biv} {μ : GridPt → ℕ}
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * Multi.triangle k ≤ 16008000)
    (hgap : (H+25)*(P.card * Multi.triangle k) + 40000000*((k+1)*(∑ p ∈ P, μ p)) <
      40000000*(Multi.triangle b - Multi.triangle (b-F.totalDegree))) :
    (Multi.allowed b F).card + ∑ p ∈ P, (indices (k-μ p)).card < 2^25 ∧
    (40000000 + H + 25) * (P.card * (indices k).card) <
      40000000 * ((Multi.allowed b F).card + ∑ p ∈ P, (indices (k-μ p)).card) := by
  rw [← Multi.size] at hrows hgap
  rw [← Multi.allowed_card hb] at hgap
  have h1 := sum_le_sum (s:=P) fun p hp => Multi.losses (hm p hp)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h1
  have h2 : ∑ p ∈ P, (indices (k-μ p)).card ≤ P.card * (indices k).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ => card_le_card fun e he => ?_
    exact mem_indices.mpr ((mem_indices.mp he).trans (Nat.sub_le ..))
  have h3 : (Multi.allowed b F).card ≤ 501501 := by
    rw [Multi.allowed_card hb]
    refine (Nat.sub_le _ _).trans ?_
    exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
      (Nat.add_le_add_right hb' 2))
  rw [Nat.add_assoc 40000000 H 25, Nat.add_mul]
  omega

variable {H : ℕ} {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {b k : ℕ}

theorem auxiliary (hh : 100 ≤ H) (hB : 3*b ≤ H) (df : F.totalDegree ≤ 27) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^(H-100))
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * Multi.triangle k ≤ 16008000)
    (hgap : (H+25)*(P.card * Multi.triangle k) + 40000000*((k+1)*(∑ p ∈ P, μ p)) <
      40000000*(Multi.triangle b - Multi.triangle (b-F.totalDegree))) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ b ∧ (∀ d, (G.coeff d).natAbs ≤ 2^40000000) ∧
      (∀ d ∈ G.support, ¬ MonomialOrder.degLex.degree F ≤ d) ∧
      ∀ p ∈ P, ∃ U : Biv, ∀ d : Exp2, d 0 + d 1 < k+1 →
        (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0 := by
  have ht (p : GridPt) (hq : p ∈ P) (i : Fin 2) : (center p i).natAbs ≤ 7 := by
    obtain ⟨h1,h2⟩ := hp p hq
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp [center] <;> omega
  have hS (p : GridPt) (hq : p ∈ P) (d : Exp2) (hd : d ∈ Multi.allowed b F) (e : Exp2) :
      ((shiftAt (center p) (monomial d 1)).coeff e).natAbs ≤ 2^H := by
    have hd' := mem_indices.mp (mem_sdiff.mp hd).1
    exact (translate_monomial_le (ht p hq) d e).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 7+1) hd').trans (by
        rw [show 7+1 = 2^3 by decide,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) hB))
  obtain ⟨hc,hs⟩ := space hb hb' hm hrows hgap
  obtain ⟨G,hg,hsub,hv,hjet⟩ := multi_contact_of_bits P (Multi.allowed b F) (l:=fun p => k-μ p)
    (h:=40000000) (b:=25) (k:=k) hμ (fun p hq => (Nat.sub_add_cancel (hm p hq)).le) hS
    (fun p hq => shift_bound hh df bf _ (fun i => (ht p hq i).trans (by decide))) hc hs
  refine ⟨G,hg,?_,hv,fun _ hd => Multi.excludes (hsub hd),?_⟩
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (hsub hd)).1
  · intro p hq
    obtain ⟨U,hu⟩ := hjet p hq
    exact ⟨U,fun d hd => hu d (Nat.lt_succ_iff.mp hd)⟩

end Erdos699.Peaks.Eight.Quint.ExtendedContact
