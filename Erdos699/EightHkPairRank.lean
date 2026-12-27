module

public import Erdos699.EightHkPairBudget
public import Erdos699.EightHkNumerator
import all Erdos699.EightHkNumerator
import all Erdos699.EightFourWitness
import all Erdos699.EightFourContact
import all Erdos699.EightFourMoment
import all Erdos699.EightFourMinor
import all Erdos699.EightFourRational
import Mathlib.Tactic.Positivity

/-!
# A common minor when a pole has zero multiplicity

The Wronskian argument needs two different values only at zero and eight.
Both orders there exceed the row count. All other orders may be zero.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Pair
open Polynomial Nine FourPoint

set_option maxHeartbeats 3400000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {K : Type*} [Field K]

private theorem contact_active [CharZero K] {t c : Fin 4 → K} {m : Fin 4 → ℕ} {k : ℕ} {R Q : K[X]}
    (ht : Function.Injective t) (hc : c 0 ≠ c 2)
    (h₀ : k < m 0) (h₂ : k < m 2) (hq : Q.natDegree < k)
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
    simp only [Fin.sum_univ_four] at hl hr
    omega
  by_contra hq0
  have he (i : Fin 4) (hi : k < m i) : R = C (c i) * Q := by
    by_contra he
    have hv := share (sub_ne_zero.mpr he) (hd i) ((shift R Q (c i)).trans hw)
    have hl := natDegree_le_of_dvd hv hq0
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hl
    exact hi.not_ge (hl.trans hq.le)
  exact hc (C_injective (mul_right_cancel₀ hq0 ((he 0 h₀).symm.trans (he 2 h₂))))


private theorem independent_active [CharZero K] {t c : Fin 4 → K} {m : Fin 4 → ℕ} {k : ℕ} {N : K[X]}
    (ht : Function.Injective t) (hc : c 0 ≠ c 2) (h₀ : k < m 0) (h₂ : k < m 2)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i)) :
    LinearIndependent K (hankel (denominator t m) N k).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  let D := denominator t m
  have hd : D.Monic := monic_denominator t m
  have hsize : D.natDegree = ∑ i, m i := degree_denominator t m
  have hs : k + 3 ≤ D.natDegree := by
    rw [hsize, Fin.sum_univ_four]
    omega
  have hd1 : D ≠ 1 := by intro h; rw [h, natDegree_one] at hs; omega
  let Q := ofFn k v
  have hvanish (j : ℕ) (hj : j < k+2) : moment D (Q*N %ₘ D) j = 0 := by
    rw [transfer hd, row_sum hk]
    have he := congrFun hv ⟨j,hj⟩
    rw [Finset.sum_apply] at he
    exact he
  have hlow := low_of_vanish hd hs (natDegree_modByMonic_lt (Q*N) hd hd1) hvanish
  rw [hsize] at hlow
  have hq := contact_active ht hc h₀ h₂ (ofFn_natDegree_lt hk v) hlow (residual_contact hn Q)
  have hv0 := injective_ofFn (R:=K) k (hq.trans (ofFn_zero k).symm)
  exact congrFun hv0 i


private theorem integral_minor_active {t c : Fin 4 → ℤ} {m : Fin 4 → ℕ} {k : ℕ} {N : ℤ[X]}
    (ht : Function.Injective t) (hc : c 0 ≠ c 2) (h₀ : k < m 0) (h₂ : k < m 2)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i)) :
    ∃ e : Fin k ↪ Fin (k+2), ((integralHankel t m N k).submatrix id e).det ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  obtain ⟨e,he⟩ := minor (independent_active (hφ.comp ht) (hφ.ne hc) h₀ h₂ (contact_map φ hn))
  refine ⟨e,fun hz => he ?_⟩
  rw [← integral_map, ← RingHom.map_det_submatrix, hz, map_zero]

theorem some_target (n : ℕ) (w : Quad) (m : Fin 4 → ℕ) :
    ∃ P : ℚ[X], ∀ i, (X-C (poles i))^(m i) ∣ P-C (target n w i) := by
  obtain ⟨P,hP⟩ := interpolate_on poles_injective (target n w) m Finset.univ
  exact ⟨P,fun i => hP i (Finset.mem_univ _)⟩

theorem good_places_active {n k : ℕ} {w : Quad} {m : Fin 4 → ℕ} {P : ℚ[X]}
    (hin : JointSlots.Input n w) (h₀ : k < m 0) (h₂ : k < m 2)
    (hp : ∀ i, (X - C (poles i))^(m i) ∣ P - C (target n w i)) :
    ∃ e : Fin k ↪ Fin (k+2),
      let q := ((hankel (denominator poles m) P k).submatrix id e).det
      q ≠ 0 ∧ q.den.primeFactors ⊆ {2,3,7} ∧
      ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
        (∏ p ∈ s, p^(best m p k)) ≤ q.num.natAbs * (∏ p ∈ s, p)^2 := by
  let v (i : Fin 4) : ℤ := shifts n w i
  have hd : ∀ i j, i ≠ j → nodes i - nodes j ∣ (504:ℤ) := by decide +kernel
  obtain ⟨N,hN⟩ := scaled_interpolant nodes v m hd
  let c (i : Fin 4) := scale m * v i
  have hc : c 0 ≠ c 2 := by
    have hs : scale m ≠ 0 := by unfold scale; positivity
    have hw : w.a ≤ 7 := hin.small.1
    have h14 := hin.hn14
    change scale m * ((0:ℕ):ℤ) ≠ scale m * ((n-w.a:ℕ):ℤ)
    exact fun he => (by omega : ((0:ℕ):ℤ) ≠ ((n-w.a:ℕ):ℤ)) (mul_left_cancel₀ hs he)
  obtain ⟨e,he⟩ := integral_minor_active distinct_int hc h₀ h₂ hN
  let a := ((integralHankel nodes m N k).submatrix id e).det
  let q := ((hankel (denominator poles m) P k).submatrix id e).det
  have hscale : (a:ℚ) = (scale m:ℚ)^k * q := by
    change Int.castRingHom ℚ ((integralHankel nodes m N k).submatrix id e).det = _
    rw [RingHom.map_det_submatrix, scaled_moments (w:=w) (n:=n) hN hp]
    change ((scale m:ℚ) • (hankel (denominator poles m) P k).submatrix id e).det = _
    rw [Matrix.det_smul, Fintype.card_fin]
  have hq : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hscale
    exact he (by exact_mod_cast hscale : a = 0)
  refine ⟨e,hq,Local.supported hscale,fun s hs => ?_⟩
  have hnum : q.num ≠ 0 := fun h => hq (Rat.num_eq_zero.mp h)
  have hv : (∏ p ∈ s, (p:ℤ)^(best m p k - 2)) ∣ q.num := by
    refine Finset.prod_dvd_of_coprime (fun p h₁ r h₂ hne => ?_) (fun p h₁ => ?_)
    · exact ((Nat.coprime_primes (hs p h₁).1 (hs r h₂).1).mpr hne).isCoprime.pow
    · rcases le_or_gt (best m p k) 2 with hl | hl
      · simp [Nat.sub_eq_zero_of_le hl]
      obtain ⟨J,hJ⟩ := exponent hl
      obtain ⟨hpr,h9⟩ := hs p h₁
      let : Fact p.Prime := ⟨hpr⟩
      apply cancel_scale hpr h9 hscale
      exact prime_power (p:=p) (c:=c) e (fun i => m i / p) (fun i => m i % p) J
        (distinct_mod h9) (fun i => (Nat.div_add_mod _ _).symm)
        (fun i => Nat.mod_lt _ hpr.pos) hN hJ.1 hJ.2
  have hnat : ((∏ p ∈ s, p^(best m p k - 2) : ℕ) : ℤ) ∣ q.num := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hv
  have hle : (∏ p ∈ s, p^(best m p k - 2)) ≤ q.num.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hnum)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hnat
  refine le_trans ?_ (Nat.mul_le_mul_right _ hle)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun p hmem => ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (hs p hmem).1.pos (by omega)

end Erdos699.Peaks.Eight.Hk.Pair
