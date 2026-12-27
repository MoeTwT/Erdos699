module

public import Erdos699.EightFourMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A nonzero minor at 0, 7, 8 and 9

Construct the interpolant, reduce it to the canonical representative
and obtain a nonzero determinant in every admissible dimension.
No assumptions about the prime divisors of the row are needed here.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
variable {K : Type*} [Field K]

private theorem interpolate_on {t : Fin 4 → K} (ht : Function.Injective t)
    (c : Fin 4 → K) (m : Fin 4 → ℕ) (s : Finset (Fin 4)) :
    ∃ N : K[X], ∀ i ∈ s, (X - C (t i))^(m i) ∣ N - C (c i) := by
  let f (i : Fin 4) := (X - C (t i))^(m i)
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s his ih =>
    obtain ⟨N,hN⟩ := ih
    let B := ∏ j ∈ s, f j
    have hcop : IsCoprime (f i) B := by
      refine IsCoprime.prod_right fun j hj => ?_
      exact (pairwise_coprime_X_sub_C ht (by rintro rfl; contradiction : i ≠ j)).pow
    obtain ⟨u,v,hu⟩ := hcop
    refine ⟨N + (C (c i) - N) * (v * B), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · refine ⟨(N - C (c j))*u, ?_⟩
      rw [show v * B = 1 - u * f j from eq_sub_of_add_eq' hu]
      unfold f
      ring
    · rw [add_sub_right_comm]
      exact dvd_add (hN j hj)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f hj) _) _)

theorem interpolant {t : Fin 4 → K} (ht : Function.Injective t)
    (c : Fin 4 → K) (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ N : K[X], N.natDegree < ∑ i, m i ∧
      ∀ i, (X - C (t i))^(m i) ∣ N - C (c i) := by
  obtain ⟨P,hp⟩ := interpolate_on ht c m Finset.univ
  have hd : denominator t m ≠ 1 := by
    intro he
    have h := degree_denominator t m
    rw [he, natDegree_one, Fin.sum_univ_four] at h
    have := hm 0
    omega
  refine ⟨P %ₘ denominator t m,?_,fun i => ?_⟩
  · rw [← degree_denominator t]
    exact natDegree_modByMonic_lt P (monic_denominator t m) hd
  · have h := residual_contact (t:=t) (c:=c) (m:=m) (N:=P)
      (fun j => hp j (Finset.mem_univ _)) 1 i
    simpa only [one_mul, mul_one] using h

def poles : Fin 4 → ℚ := ![0,7,8,9]

def values (n : ℕ) : Fin 4 → ℚ := ![0,(n:ℚ)-1,(n:ℚ)-2,n]

theorem poles_injective : Function.Injective poles := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [poles]

theorem four_pole_minor {n k : ℕ} {m : Fin 4 → ℕ} (hn : 2 ≤ n)
    (hm : ∀ i, k < m i) :
    ∃ N : ℚ[X], N.natDegree < ∑ i, m i ∧
      (∀ i, (X - C (poles i))^(m i) ∣ N - C (values n i)) ∧
      ∃ e : Fin k ↪ Fin (k+2), ((hankel (denominator poles m) N k).submatrix id e).det ≠ 0 := by
  obtain ⟨N,hdeg,hN⟩ := interpolant poles_injective (values n) m (fun i => Nat.zero_lt_of_lt (hm i))
  have hc : values n 0 ≠ values n 1 := by
    change (0:ℚ) ≠ (n:ℚ)-1
    have h : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    exact (sub_pos.mpr h).ne
  exact ⟨N,hdeg,hN,minor (independent poles_injective hc hm hN)⟩

end Erdos699.Peaks.Eight.FourPoint
