module

public import Erdos699.EightMultiContact
import Erdos699.EightGeoBezout
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Auxiliary intersection for an integral prime equation

Localizing at nonzero integer constants preserves the prime because
its positive degree prevents it from dividing any of these constants.
Translation and the passage to rational coefficients commute.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset JetCover

set_option Elab.async false
set_option maxHeartbeats 1800000

private abbrev φ := algebraMap ℤ ℚ
private abbrev liftQ := MvPolynomial.map (σ:=Fin 2) φ

private theorem injQ : Function.Injective φ := by
  intro a b h
  exact Int.cast_injective (α:=ℚ) h

private theorem degreeQ (F : Biv) : (liftQ F).totalDegree = F.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective F injQ]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem primeQ {F : Biv} (hf : Prime F) (hd : 0 < F.totalDegree) :
    Prime (liftQ F) := by
  let M := (nonZeroDivisors ℤ).map (C (σ:=Fin 2))
  let I : Ideal Biv := Ideal.span {F}
  have hdis : Disjoint (M : Set Biv) (I : Set Biv) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ h
    have hz : C (σ:=Fin 2) a ≠ 0 := (map_ne_zero_iff _ (C_injective (Fin 2) ℤ)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)
    have hle := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) hz
    rw [totalDegree_C] at hle
    exact hd.not_ge hle
  have hi : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hm := IsLocalization.isPrime_of_isPrime_disjoint M (Plane ℚ) I hi hdis
  rw [MvPolynomial.algebraMap_def,show I = Ideal.span {F} by rfl,Ideal.map_span,
    Set.image_singleton] at hm
  have hn : liftQ F ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective φ injQ)).mpr hf.ne_zero
  exact (Ideal.span_singleton_prime hn).mp hm

private theorem shiftQ (a : Fin 2 → ℤ) (F : Biv) :
    translate (φ ∘ a) (liftQ F) = liftQ (shiftAt a F) := by
  have he : (translate (φ ∘ a) : Plane ℚ →+* Plane ℚ).comp liftQ =
      liftQ.comp (shiftAt a : Biv →+* Biv) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      have h₁ (c : ℚ) : translate (φ ∘ a) (C c) = C c := aeval_C _ _
      have h₂ : shiftAt a (C z) = C z := aeval_C _ _
      change translate (φ ∘ a) (liftQ (C z)) = liftQ (shiftAt a (C z))
      rw [h₂,map_C,h₁]
    · intro i
      have h₁ : translate (φ ∘ a) (X i) = X i + C (φ (a i)) := aeval_X _ _
      have h₂ : shiftAt a (X i) = X i + C (a i) := aeval_X _ _
      change translate (φ ∘ a) (liftQ (X i)) = liftQ (shiftAt a (X i))
      rw [h₂,map_X,h₁,map_add,map_X,map_C]
  exact DFunLike.congr_fun he F

private theorem orderQ {F : Biv} {a : Fin 2 → ℤ} {m : ℕ}
    (h : ∀ e : Exp2, e 0 + e 1 < m → (shiftAt a F).coeff e = 0) :
    liftQ F ∈ pointIdeal (φ ∘ a) ^ m := by
  let T := JetCover.translate (φ ∘ a)
  have hm : T (liftQ F) ∈ Ideal.map (T : Plane ℚ →+* Plane ℚ) (pointIdeal (φ ∘ a) ^ m) := by
    rw [show T = JetCover.translate (φ ∘ a) by rfl,Ideal.map_pow,map_pointIdeal,mem_pow_idealOfVars_iff']
    intro e he
    rw [degree_two] at he
    rw [shiftQ,coeff_map,h e he,map_zero]
  obtain ⟨x,hx,he⟩ := (Ideal.mem_map_iff_of_surjective _ T.surjective).mp hm
  exact (T.injective he) ▸ hx

theorem auxiliary {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ}
    (hf : Prime F)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (k : GridPt → ℕ) {b : ℕ} (hb : b < F.totalDegree)
    (hc : (∑ p ∈ P, k p * (k p+1) / 2) < (b+1)*(b+2)/2) :
    (∑ p ∈ P, μ p * k p) ≤ F.totalDegree * b := by
  let q : P → Fin 2 → ℚ := fun p => φ ∘ center p.val
  have hq : Function.Injective q := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · exact Nat.cast_injective (R:=ℤ) (injQ (congrFun he 0))
    · exact Nat.cast_injective (R:=ℤ) (injQ (congrFun he 1))
  have hcost : (∑ p : P, tri (k p.val)) < tri (b+1) := by
    rw [← sum_attach] at hc
    exact hc
  have ht := Intersection.auxiliary q hq (fun p => μ p.val) (fun p => k p.val)
    (primeQ hf (by omega)) (fun p => orderQ (hm p.val p.property))
    (e:=b) (by rw [degreeQ]; exact hb) hcost
  rw [degreeQ] at ht
  rw [← sum_attach]
  exact ht

end Erdos699.Peaks.Eight.Quint.Geo
