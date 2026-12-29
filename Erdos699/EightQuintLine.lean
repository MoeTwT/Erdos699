module

public import Erdos699.EightQuintLineOrder

/-!
# Splitting of a vertical restriction at equality

Only the pure fifth power of Y contributes to the leading coefficient.
In particular the scalar in the split formula is independent of the row.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Line

theorem vertical_eval (x y : ℤ) (F : Biv) :
    (restrict 0 0 x F).eval y = eval ![x,y] F := by
  have maps : (Polynomial.evalRingHom y).comp (restrict 0 0 x) = eval ![x,y] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [restrict]
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [restrict,coords]
  exact DFunLike.congr_fun maps F

theorem vertical_coeff (x : ℤ) {F : Biv} (he : F.totalDegree = 5) :
    (restrict 0 0 x F).coeff 5 = F.coeff (expPair 0 5) := by
  have h0 : restrict 0 0 x (X 0) = Polynomial.C x := by simp [restrict,coords]
  have h1 : restrict 0 0 x (X 1) = Polynomial.X := by simp [restrict,coords]
  have hc (d : Exp2) (z : ℤ) : (restrict 0 0 x (monomial d z)).coeff 5 =
      if 5 = d 1 then z * x^(d 0) else 0 := by
    rw [monomial_fin_two,map_mul,map_mul,map_pow,map_pow,h0,h1]
    have hC : restrict 0 0 x (C z) = Polynomial.C z := eval₂Hom_C _ _ _
    rw [hC,← map_pow,← map_mul,Polynomial.coeff_C_mul_X_pow]
  conv_lhs => rw [as_sum F,map_sum,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (expPair 0 5)]
  · simp [hc]
  · intro d hd hne
    rw [hc,ite_eq_right]
    intro h
    have hle := mem_indices.mp (support_le he.le hd)
    apply hne
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [expPair_zero,expPair_one] <;> omega
  · intro hn
    rw [notMem_support_iff.mp hn]
    simp

end Line

/-- With five prescribed orders on a vertical line the restriction is exactly
the product of the corresponding linear factors times the pure Y coefficient. -/
theorem vertical_split {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (x : ℤ) (T : Finset ℕ) (m : ℕ → ℕ)
    (h : ∀ t ∈ T, ∀ d : Exp2, d 0 + d 1 < m t →
      (shiftAt ![x,(t:ℤ)] F).coeff d = 0) (hsum : ∑ t ∈ T, m t = 5) :
    F.coeff (expPair 0 5) ≠ 0 ∧
    ∀ y : ℤ, eval ![x,y] F = F.coeff (expPair 0 5) * ∏ t ∈ T, (y-(t:ℤ))^(m t) := by
  have hd := Line.factors_dvd 0 0 x _ (Line.vertical_coords x) F T m h
  have hn := Line.restrict_ne_zero ha he 0 1 (by decide) 0 x
  have hdeg := (Line.factors_degree T m).trans hsum
  have heq : (Line.restrict 0 0 x F).natDegree = 5 :=
    Nat.le_antisymm ((Line.degree_le 0 0 x F).trans_eq he)
      (hdeg.symm.trans_le (Polynomial.natDegree_le_of_dvd hd hn))
  have hl : (Line.restrict 0 0 x F).leadingCoeff = F.coeff (expPair 0 5) := by
    rw [Polynomial.leadingCoeff,heq,Line.vertical_coeff x he]
  refine ⟨hl ▸ Polynomial.leadingCoeff_ne_zero.mpr hn, ?_⟩
  have hpoly := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (Line.factors_monic T m) hd (heq.trans hdeg.symm).le
  intro y
  rw [← Line.vertical_eval,hpoly,hl,Polynomial.eval_mul,Polynomial.eval_C,Line.factors,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

end Erdos699.Peaks.Eight.Quint
