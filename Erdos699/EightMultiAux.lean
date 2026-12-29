module

public import Erdos699.EightMultiSize
public import Erdos699.EightDoubleEscape
public import Erdos699.EightDecicRoot
public import Erdos699.EightMoreOverlap
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Auxiliary curves with prescribed contact at several marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Multi
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem shift_bound {F : Biv} (df : F.totalDegree ≤ 10)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^4000) (p : Fin 2 → ℤ)
    (hp : ∀ i, (p i).natAbs ≤ 10) (d : Exp2) :
    ((shiftAt p F).coeff d).natAbs ≤ 2^4050 := by
  have hc : F.support.card ≤ 66 := (card_le_card (support_le df)).trans
    (by rw [indices_card]; decide +kernel)
  conv_lhs => rw [as_sum F, map_sum, MvPolynomial.coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hC (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  calc
    _ ≤ ∑ _m ∈ F.support, (2^4000 * 11^10 : ℕ) := by
      apply sum_le_sum
      intro m hm
      have he : (monomial m (F.coeff m) : Biv) = C (F.coeff m) * monomial m 1 := by
        rw [C_mul_monomial, mul_one]
      rw [he, map_mul, hC, coeff_C_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (bf m) ((translate_monomial_le hp m d).trans
        (Nat.pow_le_pow_right (by decide) (mem_indices.mp (support_le df hm))))
    _ = F.support.card * (2^4000 * 11^10) := by rw [sum_const, smul_eq_mul]
    _ ≤ 66 * (2^4000 * 11^10) := Nat.mul_le_mul_right _ hc
    _ ≤ 2^4050 := by decide +kernel

variable {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {b k : ℕ}

theorem auxiliary (df : F.totalDegree ≤ 10) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^4000)
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 59) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * triangle k ≤ 17500)
    (hgap : (k+1)*(∑ p ∈ P, μ p) + 9 ≤ triangle b - triangle (b-F.totalDegree)) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ b ∧ (∀ d, (G.coeff d).natAbs ≤ 2^8000000) ∧
      (∀ d ∈ G.support, ¬ MonomialOrder.degLex.degree F ≤ d) ∧
      ∀ p ∈ P, ∃ U : Biv, ∀ d : Exp2, d 0 + d 1 < k+1 →
        (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0 := by
  have ht (p : GridPt) (hq : p ∈ P) (i : Fin 2) : (center p i).natAbs ≤ 10 := by
    obtain ⟨h1,h2⟩ := hp p hq
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp [center] <;> omega
  have hS (p : GridPt) (hq : p ∈ P) (d : Exp2) (hd : d ∈ allowed b F) (e : Exp2) :
      ((shiftAt (center p) (monomial d 1)).coeff e).natAbs ≤ 2^4050 := by
    have hd' := mem_indices.mp (mem_sdiff.mp hd).1
    exact (translate_monomial_le (ht p hq) d e).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 10+1) (hd'.trans hb')).trans (by decide +kernel))
  obtain ⟨hc,hs⟩ := budget hb hb' hm hrows hgap
  obtain ⟨G,hg,hsub,hv,hjet⟩ := multi_contact_of_bits P (allowed b F) (l:=fun p => k-μ p)
    (h:=8000000) (b:=15) (k:=k) hμ (fun p hq => (Nat.sub_add_cancel (hm p hq)).le) hS
    (fun p hq => shift_bound df bf _ (ht p hq)) hc hs
  refine ⟨G,hg,?_,hv,fun _ hd => excludes (hsub hd),?_⟩
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (hsub hd)).1
  · intro p hq
    obtain ⟨U,hu⟩ := hjet p hq
    exact ⟨U,fun d hd => hu d (Nat.lt_succ_iff.mp hd)⟩

theorem local_dvd {n j : ℕ} {G U : Biv} {p : GridPt}
    (ht : p.1 ≤ n) (hs : p.2 ≤ j) (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hjet : ∀ d : Exp2, d 0 + d 1 < k+1 →
      (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0) :
    (Nat.gcd (n-p.1) (j-p.2))^(k+1) ∣ (eval ![(n:ℤ),(j:ℤ)] G).natAbs := by
  let q := ![((n-p.1:ℕ):ℤ),((j-p.2:ℕ):ℤ)]
  have heq : q + center p = ![(n:ℤ),(j:ℤ)] := by
    funext i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;>
      simp [q,center] <;> omega
  have hdiv := jet_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (n-p.1) (j-p.2)))
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (n-p.1) (j-p.2))) hjet
  change _ ∣ eval q (shiftAt (center p) G + U * shiftAt (center p) F) at hdiv
  rw [map_add, map_mul, translate_eval, translate_eval, heq, hF, mul_zero, add_zero] at hdiv
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv

end Erdos699.Peaks.Eight.Quint.Multi
