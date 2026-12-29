module

public import Erdos699.EightQuintLineCore

/-!
# Multiplicity bounds on integer lines

At a marked point both translated coordinates are multiples of the
univariate linear factor. Products of powers for distinct parameters divide
the restriction since the linear factors are pairwise relatively prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Line

theorem power_dvd (j : Fin 2) (a b t : ℤ) (p : Fin 2 → ℤ)
    (hp : ∀ i, (coords j a b i).eval t = p i) (F : Biv) (m : ℕ)
    (hm : ∀ d : Exp2, d 0 + d 1 < m → (shiftAt p F).coeff d = 0) :
    (Polynomial.X - Polynomial.C t)^m ∣ restrict j a b F := by
  let z := fun i => coords j a b i - Polynomial.C (p i)
  let r := eval₂Hom Polynomial.C z
  have hd (i : Fin 2) : Polynomial.X - Polynomial.C t ∣ z i := by
    apply Polynomial.dvd_iff_isRoot.mpr
    dsimp only [z]
    rw [Polynomial.IsRoot.def,Polynomial.eval_sub,hp,Polynomial.eval_C,sub_self]
  have maps : r.comp (shiftAt p : Biv →+* Biv) = restrict j a b := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change r (aeval (fun i => X i + C (p i)) (C c)) = _
      simp [r,restrict]
    · intro i
      change r (aeval (fun i => X i + C (p i)) (X i)) = _
      rw [aeval_X,map_add]
      simp only [r,restrict,eval₂Hom_C,eval₂Hom_X',z,sub_add_cancel]
  rw [← maps,RingHom.comp_apply]
  change _ ∣ r (shiftAt p F)
  rw [as_sum (shiftAt p F),map_sum]
  apply Finset.dvd_sum
  intro d hd'
  have hle : m ≤ d 0 + d 1 := le_of_not_gt fun h => mem_support_iff.mp hd' (hm d h)
  rw [monomial_fin_two,map_mul,map_mul,map_pow,map_pow,mul_assoc]
  apply dvd_mul_of_dvd_right
  refine (pow_dvd_pow _ hle).trans ?_
  rw [pow_add]
  simp only [r,eval₂Hom_X']
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hd 0) _) (pow_dvd_pow_of_dvd (hd 1) _)

def factors (T : Finset ℕ) (m : ℕ → ℕ) : Polynomial ℤ :=
  ∏ t ∈ T, (Polynomial.X - Polynomial.C (t:ℤ))^(m t)

theorem factors_monic (T : Finset ℕ) (m : ℕ → ℕ) : (factors T m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => (Polynomial.monic_X_sub_C _).pow _

theorem factors_degree (T : Finset ℕ) (m : ℕ → ℕ) :
    (factors T m).natDegree = ∑ t ∈ T, m t := by
  rw [factors, Polynomial.natDegree_prod_of_monic _ _
    (fun _ _ => (Polynomial.monic_X_sub_C _).pow _)]
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]

theorem factors_dvd (j : Fin 2) (a b : ℤ) (p : ℕ → Fin 2 → ℤ)
    (hp : ∀ (t : ℕ) i, (coords j a b i).eval (t:ℤ) = p t i)
    (F : Biv) (T : Finset ℕ) (m : ℕ → ℕ)
    (hm : ∀ t ∈ T, ∀ d : Exp2, d 0 + d 1 < m t → (shiftAt (p t) F).coeff d = 0) :
    factors T m ∣ restrict j a b F := by
  refine Finset.prod_dvd_of_isRelPrime ?_ fun t ht => power_dvd j a b _ _ (hp t) _ _ (hm t ht)
  intro t _ u _ htu
  apply IsRelPrime.pow
  apply (Polynomial.irreducible_X_sub_C _).isRelPrime_iff_not_dvd.mpr
  intro hd
  have h := Polynomial.dvd_iff_isRoot.mp hd
  rw [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    sub_eq_zero] at h
  exact htu (Int.ofNat_inj.mp h)

theorem order_le {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ) (p : ℕ → Fin 2 → ℤ)
    (hp : ∀ (t : ℕ) i, (coords j a b i).eval (t:ℤ) = p t i)
    (T : Finset ℕ) (m : ℕ → ℕ)
    (hm : ∀ t ∈ T, ∀ d : Exp2, d 0 + d 1 < m t → (shiftAt (p t) F).coeff d = 0) :
    ∑ t ∈ T, m t ≤ 5 := by
  rw [← factors_degree]
  exact (Polynomial.natDegree_le_of_dvd (factors_dvd j a b p hp F T m hm)
    (restrict_ne_zero ha he j k hjk a b)).trans ((degree_le j a b F).trans_eq he)

theorem vertical_coords (x : ℤ) (t : ℕ) (i : Fin 2) :
    (coords 0 0 x i).eval (t:ℤ) = ![x,(t:ℤ)] i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [coords]

end Line

theorem line_order_le {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (k b : ℤ) (T : Finset ℕ) (m : ℕ → ℕ)
    (h : ∀ t ∈ T, ∀ d : Exp2, d 0 + d 1 < m t →
      (shiftAt ![(t:ℤ),k*(t:ℤ)+b] F).coeff d = 0) : ∑ t ∈ T, m t ≤ 5 := by
  refine Line.order_le ha he 1 0 (by decide) k b (fun t => ![(t:ℤ),k*(t:ℤ)+b]) ?_ T m h
  intro t i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Line.coords]

theorem vertical_order_le {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (x : ℤ) (T : Finset ℕ) (m : ℕ → ℕ)
    (h : ∀ t ∈ T, ∀ d : Exp2, d 0 + d 1 < m t →
      (shiftAt ![x,(t:ℤ)] F).coeff d = 0) : ∑ t ∈ T, m t ≤ 5 :=
  Line.order_le ha he 0 1 (by decide) 0 x _ (Line.vertical_coords x) T m h

end Erdos699.Peaks.Eight.Quint
