module

public import Erdos699.EightFourMinor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Principal parts of the four-pole functional

The coefficient at infinity is the sum of the top coefficients in
the four local numerators. The proof uses only Euclidean division and
pairwise coprimality of the four factors.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial Finset

variable {K : Type*} [Field K] {t c : Fin 4 → K} {m : Fin 4 → ℕ} {P : K[X]}
set_option maxHeartbeats 1600000

def away (t : Fin 4 → K) (m : Fin 4 → ℕ) (i : Fin 4) : K[X] :=
  ∏ j ∈ univ.erase i, (X-C (t j))^(m j)

theorem away_monic (t : Fin 4 → K) (m : Fin 4 → ℕ) (i : Fin 4) : (away t m i).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

theorem away_degree (t : Fin 4 → K) (m : Fin 4 → ℕ) (i : Fin 4) :
    m i + (away t m i).natDegree = (denominator t m).natDegree := by
  rw [degree_denominator, away, natDegree_prod_of_monic _ _ (fun j _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  exact add_sum_erase _ m (mem_univ i)

private theorem local_part (ht : Function.Injective t) (i : Fin 4) (hm : 0 < m i)
    (Q : K[X]) : ∃ R : K[X], R.natDegree < m i ∧ (X-C (t i))^(m i) ∣ R * away t m i - Q := by
  let f := (X-C (t i))^(m i)
  have hd : f.natDegree = m i := by simp [f, natDegree_pow]
  have hcop : IsCoprime f (away t m i) := by
    refine IsCoprime.prod_right fun j hj => ?_
    exact (pairwise_coprime_X_sub_C ht (mem_erase.mp hj).1.symm).pow
  obtain ⟨u,v,hu⟩ := hcop
  refine ⟨(Q*v) %ₘ f,?_,?_⟩
  · have hf : f ≠ 1 := by intro he; rw [he,natDegree_one] at hd; omega
    exact (natDegree_modByMonic_lt _ ((monic_X_sub_C _).pow _) hf).trans_eq hd
  · change f ∣ (Q*v) %ₘ f * away t m i - Q
    refine ⟨-Q*u - ((Q*v) /ₘ f) * away t m i,?_⟩
    rw [modByMonic_eq_sub_mul_div]
    linear_combination Q * hu

theorem sum_parts (ht : Function.Injective t) (hm : ∀ i, 0 < m i)
    (hp : ∀ i, (X-C (t i))^(m i) ∣ P-C (c i)) (Q : K[X]) :
    ∃ R : Fin 4 → K[X], (∀ i, (R i).natDegree < m i) ∧
      (∀ i, (X-C (t i))^(m i) ∣ R i * away t m i - C (c i) * Q) ∧
      ((Q*P) %ₘ (denominator t m)).coeff ((denominator t m).natDegree - 1) =
        ∑ i, (R i).coeff (m i-1) := by
  classical
  choose R hd hv using fun i => local_part ht i (hm i) (C (c i)*Q)
  refine ⟨R,hd,hv,?_⟩
  let S := ∑ i, R i * away t m i
  have he : (Q*P) %ₘ denominator t m = S %ₘ denominator t m := by
    apply modByMonic_eq_of_dvd_sub (monic_denominator t m)
    apply Finset.prod_dvd_of_coprime (fun a _ b _ h => (pairwise_coprime_X_sub_C ht h).pow)
    intro i _
    have h₁ : (X-C (t i))^(m i) ∣ Q*P - C (c i)*Q := by
      rw [mul_comm Q P, ← sub_mul]
      exact (hp i).mul_right _
    have h₂ : (X-C (t i))^(m i) ∣ S - C (c i)*Q := by
      unfold S
      rw [← add_sum_erase _ _ (mem_univ i), add_sub_right_comm]
      refine dvd_add (hv i) (Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _)
      exact dvd_prod_of_mem (fun a => (X-C (t a))^(m a))
        (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩)
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₂
  have hlt : S.natDegree < (denominator t m).natDegree := by
    have hpos := away_degree t m 0
    have := hm 0
    refine lt_of_le_of_lt (b:=(denominator t m).natDegree - 1) ?_ (by omega)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have h := hd i
    have := away_degree t m i
    omega
  rw [he,(modByMonic_eq_self_iff (monic_denominator t m)).mpr (degree_lt_degree hlt)]
  unfold S
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  have hi := hd i
  have hdeg := away_degree t m i
  rw [show (denominator t m).natDegree - 1 = m i - 1 + (away t m i).natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl,coeff_natDegree,(away_monic t m i).leadingCoeff,mul_one]

end Erdos699.Peaks.Eight.FourPoint
