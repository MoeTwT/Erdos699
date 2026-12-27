module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# The four-point polynomial obstruction for a rectangular Hankel matrix

If a short polynomial Q annihilates the first k+2 moments, its product
with the interpolant has remainder R of degree at most S-k-3. At the
four points, R agrees with four prescribed multiples of Q to high
order. The Wronskian has too many zeros unless it vanishes identically.
The vanishing then transfers each contact order to Q itself.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
variable {K : Type*} [Field K]

set_option maxHeartbeats 1200000

private def wr (f g : K[X]) : K[X] :=
  derivative f * g - f * derivative g

private theorem share [CharZero K] {x : K} {k : ℕ} {f g : K[X]} (hf : f ≠ 0)
    (h : (X - C x)^k ∣ f) (hw : wr f g = 0) : (X - C x)^k ∣ g := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    have hx := X_sub_C_ne_zero x
    have hf' : X - C x ∣ f := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h
    have hg' : X - C x ∣ g := by
      apply dvd_iff_isRoot.mpr
      apply isRoot_of_isRoot_of_dvd_derivative_mul hf _ (dvd_iff_isRoot.mp hf')
      exact ⟨derivative g, sub_eq_zero.mp hw⟩
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := hg'
    rw [pow_succ', mul_assoc] at hu
    rw [hu] at hf hw
    rw [hv] at hw ⊢
    have hp : wr ((X - C x) * ((X - C x)^k * u)) ((X - C x) * v) =
        (X - C x)^2 * wr ((X - C x)^k * u) v := by
      unfold wr
      rw [derivative_mul, derivative_mul (f := X - C x) (g := v)]
      ring
    rw [hp] at hw
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (right_ne_zero_of_mul hf) (dvd_mul_right _ _)
      ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hx)))

private theorem keep {x : K} {k : ℕ} {f g : K[X]} (h : (X - C x)^k ∣ f) :
    (X - C x)^(k-1) ∣ wr f g :=
  dvd_sub ((pow_sub_one_dvd_derivative_of_pow_dvd h).mul_right _)
    (((pow_dvd_pow (X - C x) (Nat.sub_le k 1)).trans h).mul_right _)


private theorem shift (R Q : K[X]) (c : K) : wr (R - C c * Q) Q = wr R Q := by
  unfold wr
  rw [map_sub, derivative_C_mul]
  ring

def denominator (t : Fin 4 → K) (m : Fin 4 → ℕ) :=
  ∏ i, (X - C (t i))^(m i)

theorem monic_denominator (t : Fin 4 → K) (m : Fin 4 → ℕ) :
    (denominator t m).Monic := by
  exact monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _

theorem degree_denominator (t : Fin 4 → K) (m : Fin 4 → ℕ) :
    (denominator t m).natDegree = ∑ i, m i := by
  unfold denominator
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]

theorem contact [CharZero K] {t c : Fin 4 → K} {m : Fin 4 → ℕ} {k : ℕ} {R Q : K[X]}
    (ht : Function.Injective t) (hc : c 0 ≠ c 1)
    (hm : ∀ i, k < m i) (hq : Q.natDegree < k)
    (hr : R.natDegree + k + 3 ≤ ∑ i, m i)
    (hd : ∀ i, (X - C (t i))^(m i) ∣ R - C (c i) * Q) :
    Q = 0 := by
  have hw : wr R Q = 0 := by
    by_contra hw
    have hdv : denominator t (fun i => m i - 1) ∣ wr R Q := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ h =>
        (pairwise_coprime_X_sub_C ht h).pow) (fun i _ => ?_)
      rw [← shift R Q (c i)]
      exact keep (hd i)
    have hl := natDegree_le_of_dvd hdv hw
    rw [degree_denominator] at hl
    have one (P T : K[X]) : (derivative P * T).natDegree ≤ P.natDegree + T.natDegree - 1 := by
      by_cases hp : P.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hp, derivative_C, zero_mul, natDegree_zero]
        omega
      exact natDegree_mul_le.trans (by have := natDegree_derivative_lt hp; omega)
    have hu : (wr R Q).natDegree ≤ R.natDegree + Q.natDegree - 1 := by
      apply (natDegree_sub_le _ _).trans
      refine max_le (one R Q) ?_
      rw [mul_comm, Nat.add_comm]
      exact one Q R
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have h3 := hm 3
    simp only [Fin.sum_univ_four] at hl hr
    omega
  by_contra hq0
  have he (i : Fin 4) : R = C (c i) * Q := by
    by_contra he
    have hv := share (sub_ne_zero.mpr he) (hd i) ((shift R Q (c i)).trans hw)
    have hl := natDegree_le_of_dvd hv hq0
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hl
    exact (hm i).not_ge (hl.trans hq.le)
  exact hc (C_injective (mul_right_cancel₀ hq0 ((he 0).symm.trans (he 1))))

end Erdos699.Peaks.Eight.FourPoint
