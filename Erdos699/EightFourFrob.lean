module

public import Erdos699.EightFourContact
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.CharP.Lemmas

/-!
# A short congruence over a prime field

Interpolate the constant terms to the divided multiplicities and reduce modulo
their monic product. Taking the p-th power restores p copies of each condition.
At the selected points a monic multiplier supplies the remaining multiplicities.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourFrob
open Polynomial FourPoint

set_option maxHeartbeats 1000000

/-- Polynomial interpolation to independent orders, including zero orders. -/
theorem reduced_interpolant {K : Type*} [Field K] (t c : Fin 4 → K) (e : Fin 4 → ℕ)
    (ht : Function.Injective t) :
    ∃ V : K[X], V.natDegree ≤ (∑ i, e i) - 1 ∧
      ∀ i, (X - C (t i)) ^ e i ∣ V - C (c i) := by
  let f := fun i => (X - C (t i)) ^ e i
  obtain ⟨u, hu⟩ := (exists_sum_eq_one_iff_pairwise_coprime' (s := f)).mpr
    (fun _ _ hij => (pairwise_coprime_X_sub_C ht hij).pow)
  let W := fun i => u i * ∏ j ∈ ({i} : Finset (Fin 4))ᶜ, f j
  let P := ∑ i, W i * C (c i)
  have hsum : ∑ i, W i = 1 := hu
  have hP (i : Fin 4) : f i ∣ P - C (c i) := by
    have eq : P - C (c i) = ∑ j, W j * (C (c j) - C (c i)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, P]
    rw [eq]
    apply Finset.dvd_sum
    intro j _
    by_cases h : i = j
    · simp [h]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (by simpa using h :
        i ∈ ({j} : Finset (Fin 4))ᶜ)) (u j)) _
  have hm := monic_denominator t e
  refine ⟨P %ₘ denominator t e, ?_, ?_⟩
  · rw [← degree_denominator t e]
    by_cases h : denominator t e = 1
    · simp [h]
    have := natDegree_modByMonic_lt P hm h
    omega
  · intro i
    have hd : f i ∣ denominator t e := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    rw [modByMonic_eq_sub_mul_div, sub_right_comm]
    exact dvd_sub (hP i) (hd.mul_right _)

theorem low_remainder {p : ℕ} [Fact p.Prime] (t c : Fin 4 → ZMod p)
    (m d r : Fin 4 → ℕ) (J : Finset (Fin 4)) (N : (ZMod p)[X])
    (ht : Function.Injective t) (hm : ∀ i, m i = p * d i + r i)
    (hr : ∀ i, r i < p)
    (hN : ∀ i, (X - C (t i)) ^ m i ∣ N - C (c i)) :
    ∃ Q R : (ZMod p)[X], Q.Monic ∧ Q.natDegree = ∑ i ∈ J, r i ∧
      R.natDegree ≤ (∑ i ∈ J, r i) + p * ((∑ i, (d i + if i ∈ J then 0 else 1)) - 1) ∧
      (∏ i, (X - C (t i)) ^ m i) ∣ Q * N - R := by
  let e := fun i => d i + if i ∈ J then 0 else 1
  obtain ⟨V, hdeg, hV⟩ := reduced_interpolant t c e ht
  let Q := ∏ i ∈ J, (X - C (t i)) ^ r i
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hq : Q.natDegree = ∑ i ∈ J, r i := by
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp [natDegree_pow]
  refine ⟨Q, Q * V ^ p, hQ, hq, natDegree_mul_le.trans ?_, ?_⟩
  · rw [hq, natDegree_pow]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p hdeg) _
  · refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hij => (pairwise_coprime_X_sub_C ht hij).pow) fun i _ => ?_
    have hx := pow_dvd_pow_of_dvd (hV i) p
    rw [← pow_mul, sub_pow_char (p := p) V (C (c i)), ← map_pow, ZMod.pow_card] at hx
    have hy : (X - C (t i)) ^ m i ∣ Q * (V ^ p - C (c i)) := by
      by_cases hi : i ∈ J
      · have hqi : (X - C (t i)) ^ r i ∣ Q :=
          Finset.dvd_prod_of_mem (fun j => (X - C (t j)) ^ r j) hi
        simp only [e, hi, ite_true, Nat.add_zero] at hx
        rw [hm i, Nat.add_comm, Nat.mul_comm, pow_add]
        exact mul_dvd_mul hqi hx
      · have hle : m i ≤ e i * p := by
          simp only [e, hi, ite_false, Nat.add_mul, one_mul, hm i, Nat.mul_comm (d i) p]
          have := hr i
          omega
        exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans hx) _
    rw [← mul_sub, ← sub_sub_sub_cancel_right N (V ^ p) (C (c i)), mul_sub]
    exact dvd_sub (dvd_mul_of_dvd_right (hN i) Q) hy

end Erdos699.Peaks.Eight.FourFrob
