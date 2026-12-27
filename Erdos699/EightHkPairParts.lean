module

public import Erdos699.EightFourVerticalSample
import all Erdos699.EightFourParts

/-!
# Principal parts with a missing pole

A zero order contributes a zero polynomial, whose natural degree is zero.
The disjunction below keeps this case separate from a positive order.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Polynomial Finset FourPoint

set_option maxHeartbeats 3400000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {K : Type*} [Field K] {t c : Fin 4 → K} {m : Fin 4 → ℕ} {P : K[X]}

theorem sum_active (ht : Function.Injective t) (hm : 0 < m 0)
    (hp : ∀ i, (X-C (t i))^(m i) ∣ P-C (c i)) (Q : K[X]) :
    ∃ R : Fin 4 → K[X], (∀ i, R i = 0 ∨ (R i).natDegree < m i) ∧
      (∀ i, (X-C (t i))^(m i) ∣ R i * away t m i - C (c i) * Q) ∧
      ((Q*P) %ₘ (denominator t m)).coeff ((denominator t m).natDegree - 1) =
        ∑ i, (R i).coeff (m i-1) := by
  classical
  have aux (i : Fin 4) : ∃ R : K[X], (R = 0 ∨ R.natDegree < m i) ∧
      (X-C (t i))^(m i) ∣ R * away t m i - C (c i)*Q := by
    by_cases hi : 0 < m i
    · obtain ⟨R,hR,hv⟩ := local_part ht i hi (C (c i)*Q)
      exact ⟨R,Or.inr hR,hv⟩
    · exact ⟨0,Or.inl rfl,by simp [Nat.eq_zero_of_not_pos hi]⟩
  choose R hd hv using aux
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
    refine lt_of_le_of_lt (b:=(denominator t m).natDegree - 1) ?_ (by omega)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rcases hd i with h|h
    · simp [h]
    refine natDegree_mul_le.trans ?_
    have := away_degree t m i
    omega
  rw [he,(modByMonic_eq_self_iff (monic_denominator t m)).mpr (degree_lt_degree hlt)]
  unfold S
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rcases hd i with hi|hi
  · simp [hi]
  have hdeg := away_degree t m i
  rw [show (denominator t m).natDegree - 1 = m i - 1 + (away t m i).natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl,coeff_natDegree,(away_monic t m i).leadingCoeff,mul_one]


private theorem split_active {t c : Fin 4 → ℂ} {m : Fin 4 → ℕ} {P Q : ℂ[X]}
    {R : Fin 4 → ℂ[X]} (ht : Function.Injective t) (hm : 0 < m 0)
    (hp : ∀ i, (X-C (t i))^(m i) ∣ P-C (c i))
    (hr : ∀ i, R i = 0 ∨ (R i).natDegree < m i)
    (hv : ∀ i, (X-C (t i))^(m i) ∣ R i * away t m i - Q) :
    (Q*P) %ₘ denominator t m = ∑ i, C (c i) * (R i * away t m i) := by
  classical
  let S := ∑ i, C (c i) * (R i * away t m i)
  have hlt : S.natDegree < (denominator t m).natDegree := by
    have hpos := away_degree t m 0
    refine lt_of_le_of_lt (b:=(denominator t m).natDegree - 1) ?_ (by omega)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rcases hr i with h|h
    · simp [h]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine natDegree_mul_le.trans ?_
    have := away_degree t m i
    omega
  refine Eq.trans ?_ ((modByMonic_eq_self_iff (monic_denominator t m)).mpr
    (degree_lt_degree hlt))
  apply modByMonic_eq_of_dvd_sub (monic_denominator t m)
  apply Finset.prod_dvd_of_coprime (fun a _ b _ h => (pairwise_coprime_X_sub_C ht h).pow)
  intro i _
  have h₁ : (X-C (t i))^(m i) ∣ Q*P - C (c i)*Q := by
    rw [mul_comm Q P, ← sub_mul]
    exact (hp i).mul_right _
  have h₂ : (X-C (t i))^(m i) ∣ S - C (c i)*Q := by
    unfold S
    rw [← add_sum_erase _ _ (mem_univ i), add_sub_right_comm, ← mul_sub]
    refine dvd_add ((hv i).mul_left _) (Finset.dvd_sum fun j hj =>
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _)
    exact dvd_prod_of_mem (fun a => (X-C (t a))^(m a))
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₂

theorem parts_active {t c : Fin 4 → ℂ} {m : Fin 4 → ℕ} {P Q : ℂ[X]} (ht : Function.Injective t)
    (hm : 0 < m 0) (hp : ∀ i, (X-C (t i))^(m i) ∣ P-C (c i))
    (hd : Q.natDegree + 1 < ∑ i, m i) :
    ∃ R : Fin 4 → ℂ[X], (∀ i, R i = 0 ∨ (R i).natDegree < m i) ∧
      (∑ i, (R i).coeff (m i-1)) = 0 ∧
      ((Q*P) %ₘ denominator t m).coeff ((denominator t m).natDegree-1) =
        (∑ i, c i * (R i).coeff (m i-1)) ∧
      ∀ z : ℂ, (∀ i, z ≠ t i) →
        Q.eval z / (∏ i, (z-t i)^(m i)) = (∑ i, (R i).eval z / (z-t i)^(m i)) := by
  classical
  have hone : ∀ i, (X-C (t i))^(m i) ∣ (1:ℂ[X])-C ((fun _ : Fin 4 => (1:ℂ)) i) := by
    intro i
    simp
  obtain ⟨R,hr,hv,hz⟩ := sum_active (c:=fun _ => 1) (P:=1) ht hm hone Q
  simp only [map_one, one_mul] at hv
  have hdeg : Q.natDegree+1 < (denominator t m).natDegree := by
    rwa [degree_denominator]
  have hrem : Q %ₘ denominator t m = Q :=
    (modByMonic_eq_self_iff (monic_denominator t m)).mpr (degree_lt_degree (by omega))
  refine ⟨R,hr,?_,?_,?_⟩
  · rw [← hz,mul_one,hrem]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [split_active ht hm hp hr hv, finsetSum_coeff]
    apply sum_congr rfl
    intro i _
    rcases hr i with hi|hi
    · simp [hi]
    have ha := away_degree t m i
    rw [coeff_C_mul, show (denominator t m).natDegree - 1 =
      m i - 1 + (away t m i).natDegree by omega,
      coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl,coeff_natDegree,
      (away_monic t m i).leadingCoeff,mul_one]
  · intro z hz'
    have he := split_active (c:=fun _ => 1) (P:=1) ht hm hone hr hv
    simp only [mul_one, hrem, map_one, one_mul] at he
    have hne (i) : (z-t i)^(m i) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hz' i))
    rw [div_eq_iff (prod_ne_zero_iff.mpr fun i _ => hne i), he, eval_finsetSum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [eval_mul, away, eval_prod, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_assoc, div_mul_cancel₀ _ (hne i)]
    simp only [eval_pow,eval_sub,eval_X,eval_C]

end Erdos699.Peaks.Eight.Hk.Pair
