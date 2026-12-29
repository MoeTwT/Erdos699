module

public import Erdos699.EightQuintLine

/-!
# Orders on integer lines for an arbitrary degree

The restriction of a prime polynomial of degree at least two does not
vanish identically. Equality in the order bound determines the restriction
up to its nonzero leading coefficient.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open MvPolynomial Finset Line

set_option Elab.async false
set_option maxHeartbeats 1200000

variable {F : Biv} {d : ℕ}

theorem restrict_ne_zero (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d)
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

theorem order_le (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d)
    (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ) (p : ℕ → Fin 2 → ℤ)
    (hp : ∀ (t : ℕ) i, (Line.coords j a b i).eval (t:ℤ) = p t i)
    (T : Finset ℕ) (m : ℕ → ℕ)
    (hm : ∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t → (shiftAt (p t) F).coeff e = 0) :
    ∑ t ∈ T, m t ≤ d := by
  rw [← factors_degree]
  exact (Polynomial.natDegree_le_of_dvd (factors_dvd j a b p hp F T m hm)
    (Wide.restrict_ne_zero ha he hd j k hjk a b)).trans ((degree_le j a b F).trans_eq he)

theorem graph_coords (a b : ℤ) (t : ℕ) (i : Fin 2) :
    (Line.coords 1 a b i).eval (t:ℤ) = ![(t:ℤ),a*(t:ℤ)+b] i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Line.coords]

theorem line_order_le (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d)
    (a b : ℤ) (T : Finset ℕ) (m : ℕ → ℕ)
    (h : ∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t →
      (shiftAt ![(t:ℤ),a*(t:ℤ)+b] F).coeff e = 0) : ∑ t ∈ T, m t ≤ d :=
  Wide.order_le ha he hd 1 0 (by decide) a b _ (graph_coords a b) T m h

theorem vertical_order_le (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d)
    (x : ℤ) (T : Finset ℕ) (m : ℕ → ℕ)
    (h : ∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t →
      (shiftAt ![x,(t:ℤ)] F).coeff e = 0) : ∑ t ∈ T, m t ≤ d :=
  Wide.order_le ha he hd 0 1 (by decide) 0 x _ (vertical_coords x) T m h

theorem saturated (ha : Prime F) (he : F.totalDegree = d) (hd : 2 ≤ d)
    (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ) (p : ℕ → Fin 2 → ℤ)
    (hp : ∀ (t : ℕ) i, (Line.coords j a b i).eval (t:ℤ) = p t i)
    (T : Finset ℕ) (m : ℕ → ℕ)
    (hm : ∀ t ∈ T, ∀ e : Exp2, e 0 + e 1 < m t → (shiftAt (p t) F).coeff e = 0)
    (hs : ∑ t ∈ T, m t = d) :
    (restrict j a b F).coeff d ≠ 0 ∧
    restrict j a b F = Polynomial.C ((restrict j a b F).coeff d) * factors T m := by
  have hdiv := factors_dvd j a b p hp F T m hm
  have hn := Wide.restrict_ne_zero ha he hd j k hjk a b
  have hdeg := (factors_degree T m).trans hs
  have heq : (restrict j a b F).natDegree = d :=
    Nat.le_antisymm ((degree_le j a b F).trans_eq he)
      (hdeg.symm.trans_le (Polynomial.natDegree_le_of_dvd hdiv hn))
  have hl : (restrict j a b F).coeff d = (restrict j a b F).leadingCoeff := by
    rw [Polynomial.leadingCoeff,heq]
  rw [hl]
  exact ⟨Polynomial.leadingCoeff_ne_zero.mpr hn,
    Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (factors_monic T m) hdiv (heq.trans hdeg.symm).le⟩

end Erdos699.Peaks.Eight.Quint.Wide
