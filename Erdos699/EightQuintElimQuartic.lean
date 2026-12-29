module

public import Erdos699.EightQuintIndices
public import Erdos699.EightSoloGridEscapeRank

/-!
# The quartic obstruction for bivariate polynomials

The fifteen exponent pairs used by the existing quartic obstruction
enumerate exactly the bivariate monomials of total degree at most four.
Reading off those coefficients preserves every integral evaluation.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000

private def quarticExp (i : Fin 15) : Exp2 := expPair (Box.dx i) (Box.dy i)

private theorem quarticExp_injective : Function.Injective quarticExp := by
  have h : ∀ i j, Box.dx i = Box.dx j → Box.dy i = Box.dy j → i = j := by decide +kernel
  intro i j hij
  apply h
  · simpa only [quarticExp, expPair_zero] using congrArg (fun d : Exp2 => d 0) hij
  · simpa only [quarticExp, expPair_one] using congrArg (fun d : Exp2 => d 1) hij

private theorem quarticExp_image : univ.image quarticExp = indices 4 := by
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    rw [mem_indices, quarticExp, expPair_zero, expPair_one]
    exact Box.deg i
  rw [indices_card, card_image_of_injective _ quarticExp_injective, card_univ, Fintype.card_fin]
  decide +kernel

private theorem quartic_form (A : Biv) (hne : A ≠ 0) (ha : A.totalDegree ≤ 4) :
    ∃ P : Poly, (∃ x y : ℤ, P.val x y ≠ 0) ∧ ∀ x y : ℤ, P.val x y = eval ![x,y] A := by
  have hs : A.support ⊆ univ.image quarticExp := quarticExp_image.symm ▸ support_le ha
  let a : Fin 15 → ℤ := fun i => A.coeff (quarticExp i)
  refine ⟨Box.pack a, Poly.exists_ne_zero (Box.pack_ne ?_), ?_⟩
  · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hs hd)
    exact ⟨i, MvPolynomial.mem_support_iff.mp hd⟩
  intro x y
  have he : eval ![x,y] A =
      ∑ d ∈ univ.image quarticExp, A.coeff d * ∏ i, ![x,y] i ^ d i := by
    rw [eval_eq']
    apply sum_subset hs
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [he, sum_image quarticExp_injective.injOn, Box.val_pack]
  apply sum_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  simp only [a, Box.mono, quarticExp, expPair_zero, expPair_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]

set_option exponentiation.threshold 1000000000 in
private theorem quartic_bound {a : ℕ} (h : 0 < a) : a^2000 ≤ a^24361500 :=
  Nat.pow_le_pow_right h (by decide)

theorem no_four {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (A : Biv) (hne : A ≠ 0) (ha : A.totalDegree ≤ 4)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (eval ![(t:ℤ),(s:ℤ)] A).natAbs ≤ 2^2000) :
    eval ![(n:ℤ),(j:ℤ)] A ≠ 0 := by
  obtain ⟨P, hp, he⟩ := quartic_form A hne ha
  rw [← he]
  apply Solo.no_high_quartic hij hj hbad hr P hp
  intro t ht s hs
  rw [he]
  exact (hl t ht s hs).trans (quartic_bound (by decide : 0 < 2))

end Erdos699.Peaks.Eight.Quint
