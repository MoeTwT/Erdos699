module

public import Erdos699.EightFourReduction
public import Erdos699.EightFourFrob

/-!
# Integral Hankel matrices and reduction at a prime

Use one integral matrix for the characteristic-zero rank proof and
the determinant divisibility proofs at every good prime. Reduction
commutes with the moment formula because the denominator is monic.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
set_option maxHeartbeats 1800000

def integralHankel (t : Fin 4 → ℤ) (m : Fin 4 → ℕ) (N : ℤ[X]) (k : ℕ) :
    Matrix (Fin k) (Fin (k+2)) ℤ :=
  Matrix.of fun i j =>
    ((X^(i.val+j.val) * N) %ₘ (∏ a, (X - C (t a))^(m a))).coeff ((∑ a, m a)-1)

variable {K : Type*} [Field K]

theorem integral_map (φ : ℤ →+* K) (t : Fin 4 → ℤ) (m : Fin 4 → ℕ) (N : ℤ[X]) (k : ℕ) :
    (integralHankel t m N k).map φ =
      hankel (denominator (φ ∘ t) m) (N.map φ) k := by
  have hd : Monic (∏ a, (X - C (t a))^(m a)) :=
    monic_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)
  ext i j
  simp only [Matrix.map_apply, integralHankel, Matrix.of_apply, hankel, moment, degree_denominator]
  rw [← coeff_map, map_modByMonic φ hd, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_prod]
  simp only [denominator, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Function.comp_apply]

theorem contact_map (φ : ℤ →+* K) {t c : Fin 4 → ℤ} {m : Fin 4 → ℕ} {N : ℤ[X]}
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i)) (i : Fin 4) :
    (X - C ((φ ∘ t) i))^(m i) ∣ N.map φ - C ((φ ∘ c) i) := by
  have h := Polynomial.map_dvd φ (hn i)
  simpa only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Function.comp_apply] using h

theorem integral_minor {t c : Fin 4 → ℤ} {m : Fin 4 → ℕ} {k : ℕ} {N : ℤ[X]}
    (ht : Function.Injective t) (hc : c 0 ≠ c 1) (hm : ∀ i, k < m i)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i)) :
    ∃ e : Fin k ↪ Fin (k+2), ((integralHankel t m N k).submatrix id e).det ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  obtain ⟨e,he⟩ := minor (independent (hφ.comp ht) (hφ.ne hc) hm (contact_map φ hn))
  refine ⟨e,fun hz => he ?_⟩
  rw [← integral_map, ← RingHom.map_det_submatrix, hz, map_zero]

theorem prime_power {p k b : ℕ} [Fact p.Prime] {t c : Fin 4 → ℤ} {m : Fin 4 → ℕ}
    {N : ℤ[X]} (e : Fin k → Fin (k+2)) (d r : Fin 4 → ℕ) (J : Finset (Fin 4))
    (ht : Function.Injective (fun i => (t i : ZMod p)))
    (hm : ∀ i, m i = p * d i + r i) (hr : ∀ i, r i < p)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i))
    (hb : (∑ i ∈ J, r i) + b ≤ k)
    (hs : (∑ i ∈ J, r i) + p * ((∑ i, (d i + if i ∈ J then 0 else 1)) - 1) +
      b + k + 2 ≤ ∑ i, m i) :
    (p:ℤ)^b ∣ ((integralHankel t m N k).submatrix id e).det := by
  let φ := Int.castRingHom (ZMod p)
  obtain ⟨Q,T,hq,hd,hl,hv⟩ := FourFrob.low_remainder (φ ∘ t) (φ ∘ c) m d r J
    (N.map φ) ht hm hr (contact_map φ hn)
  refine reduction_dvd _ _ φ (ZMod.ringHom_surjective φ)
    (fun x => (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp)
    (monic_denominator (φ ∘ t) m) hq hv (by omega) ?_ e 1 ?_
  · rw [degree_denominator]
    omega
  · intro i j
    rw [one_mul, ← integral_map]
    rfl

end Erdos699.Peaks.Eight.FourPoint
