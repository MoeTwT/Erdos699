module

public import Erdos699.EightQuintFactorCore
public import Erdos699.EightQuintIndices
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Restricting an integral prime quintic to a line

Use either coordinate as the parameter. The restriction has degree at most
five, and if it vanished identically the equation of the line would divide
the quintic. The graph construction follows `JetLine` over the integers.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Line
open MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1200000

def coords (j : Fin 2) (a b : ℤ) (i : Fin 2) : Polynomial ℤ :=
  if i = j then Polynomial.C a * Polynomial.X + Polynomial.C b else Polynomial.X

def restrict (j : Fin 2) (a b : ℤ) : Biv →+* Polynomial ℤ :=
  eval₂Hom Polynomial.C (coords j a b)

def equation (j k : Fin 2) (a b : ℤ) : Biv := X j - (C a * X k + C b)

theorem degree_le (j : Fin 2) (a b : ℤ) (F : Biv) :
    (restrict j a b F).natDegree ≤ F.totalDegree := by
  have ht (i : Fin 2) : (coords j a b i).natDegree ≤ 1 := by
    unfold coords
    split
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · simp
  change (eval₂ Polynomial.C (coords j a b) F).natDegree ≤ F.totalDegree
  rw [eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro d hd
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans (le_totalDegree hd)
  intro i _
  exact Polynomial.natDegree_pow_le.trans
    ((Nat.mul_le_mul_left _ (ht i)).trans_eq (Nat.mul_one _))

theorem equation_degree (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ) :
    (equation j k a b).totalDegree = 1 := by
  apply Nat.le_antisymm
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; decide))
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h)
  have ev (z : ℤ) := congrArg (eval (fun i ↦ if i = j then z else 0)) he
  have h0 := ev b
  have h1 := ev (1 + b)
  simp [equation, hjk.symm] at h0 h1
  omega

theorem equation_dvd (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ) {F : Biv}
    (hz : restrict j a b F = 0) : equation j k a b ∣ F := by
  let lift : Polynomial ℤ →+* Biv := Polynomial.eval₂RingHom C (X k)
  let g := fun i => lift (coords j a b i)
  have maps : lift.comp (restrict j a b) = (aeval (R := ℤ) g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lift,restrict]
    · intro i
      simp [g,restrict]
  have hg : aeval g F = 0 := by
    change (aeval (R := ℤ) g).toRingHom F = 0
    rw [← maps,RingHom.comp_apply,hz,map_zero]
  have hd : ∀ i : Fin 2, equation j k a b ∣ X i - g i := by
    intro i
    rcases (show i = j ∨ i = k by omega) with rfl | rfl
    · have hC (z : ℤ) : lift (Polynomial.C z) = C z := Polynomial.eval₂_C _ _
      have hX : lift Polynomial.X = X k := Polynomial.eval₂_X _ _
      simp only [g,coords,equation,ite_true,map_add,map_mul,hC,hX,dvd_refl]
    · simp [g,coords,lift,hjk.symm]
  simpa only [aeval_X_left_apply, hg, sub_zero] using dvd_aeval_sub_of_forall_dvd_sub F hd

theorem restrict_ne_zero {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ) : restrict j a b F ≠ 0 := by
  intro hz
  have hdeg := equation_degree j k hjk a b
  have hne : equation j k a b ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hnu : ¬IsUnit (equation j k a b) := by
    intro hu
    apply (hu.map (eval (fun i => if i = j then b else 0))).ne_zero
    simp [equation,hjk.symm]
  have hass := (ha.irreducible.dvd_iff.mp (equation_dvd j k hjk a b hz)).resolve_left hnu
  have := totalDegree_le_of_dvd_of_isDomain hass.dvd hne
  omega

end Erdos699.Peaks.Eight.Quint.Line
