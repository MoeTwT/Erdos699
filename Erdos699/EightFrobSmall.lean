module

public import Erdos699.EightFrobShift
public import Erdos699.EightFourMass
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Rank divisibility also for primes below the row count

Take h = k / p in the rational interpolation. After raising to the p-th
power, the degree thresholds match the earlier test with k replaced by k % p.
The Hankel minor itself still has k rows.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight
open Polynomial FourPoint
set_option maxHeartbeats 2800000
set_option Elab.async false

theorem FourFrob.shifted_remainder {p : ℕ} [Fact p.Prime] (t c : Fin 4 → ZMod p)
    (m d r : Fin 4 → ℕ) (J : Finset (Fin 4)) (N : (ZMod p)[X]) (h : ℕ)
    (ht : Function.Injective t) (hm : ∀ i, m i = p * d i + r i)
    (hr : ∀ i, r i < p)
    (hh : h < ∑ i, (d i + if i ∈ J then 0 else 1))
    (hN : ∀ i, (X - C (t i)) ^ m i ∣ N - C (c i)) :
    ∃ Q R : (ZMod p)[X], Q.Monic ∧ Q.natDegree ≤ (∑ i ∈ J, r i) + p*h ∧
      R.natDegree ≤ (∑ i ∈ J, r i) + p * ((∑ i, (d i + if i ∈ J then 0 else 1)) - 1 - h) ∧
      (∏ i, (X - C (t i)) ^ m i) ∣ Q * N - R := by
  let e := fun i => d i + if i ∈ J then 0 else 1
  obtain ⟨A,V,hA,ha,hv,hV⟩ := FourFrob.rational_interpolant t c e ht h hh
  let U := ∏ i ∈ J, (X - C (t i)) ^ r i
  have hU : U.Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hu : U.natDegree = ∑ i ∈ J, r i := by
    unfold U
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp [natDegree_pow]
  refine ⟨U*A^p,U*V^p,hU.mul (hA.pow p),natDegree_mul_le.trans ?_,
    natDegree_mul_le.trans ?_,?_⟩
  · rw [hu,natDegree_pow]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p ha) _
  · rw [hu,natDegree_pow]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p hv) _
  refine Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hij => (pairwise_coprime_X_sub_C ht hij).pow) fun i _ => ?_
  have hx := pow_dvd_pow_of_dvd (hV i) p
  rw [← pow_mul, sub_pow_char (p := p), mul_pow, ← map_pow, ZMod.pow_card] at hx
  have hy : (X - C (t i)) ^ m i ∣ U * (V ^ p - A^p * C (c i)) := by
    by_cases hi : i ∈ J
    · have hui : (X - C (t i)) ^ r i ∣ U :=
        Finset.dvd_prod_of_mem (fun j => (X - C (t j)) ^ r j) hi
      simp only [e, hi, ite_true, Nat.add_zero] at hx
      rw [hm i, Nat.add_comm, Nat.mul_comm, pow_add]
      exact mul_dvd_mul hui hx
    · have hle : m i ≤ e i * p := by
        simp only [e, hi, ite_false, Nat.add_mul, one_mul, hm i, Nat.mul_comm (d i) p]
        have := hr i
        omega
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hle).trans hx) _
  have he : U*A^p*N-U*V^p =
      U*A^p*(N-C (c i))-U*(V^p-A^p*C (c i)) := by ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (hN i) _) hy

theorem FourPoint.prime_power_mod {p k b : ℕ} [Fact p.Prime] {t c : Fin 4 → ℤ}
    {m : Fin 4 → ℕ} {N : ℤ[X]} (e : Fin k → Fin (k+2)) (J : Finset (Fin 4))
    (ht : Function.Injective (fun i => (t i : ZMod p)))
    (hm₀ : k < m 0) (hm₂ : k < m 2)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i))
    (hb : enough m p (k%p) b J) :
    (p:ℤ)^b ∣ ((integralHankel t m N k).submatrix id e).det := by
  have hp : p.Prime := Fact.out
  have hm (i : Fin 4) : m i = p * (m i / p) + m i % p := (Nat.div_add_mod _ _).symm
  have hr (i : Fin 4) : m i % p < p := Nat.mod_lt _ hp.pos
  by_cases hsmall : k < p
  · rw [Nat.mod_eq_of_lt hsmall] at hb
    exact prime_power (p:=p) (c:=c) e (fun i => m i / p) (fun i => m i % p) J ht hm hr hn hb.1 hb.2
  have hpos := Nat.div_pos (le_of_not_gt hsmall) hp.pos
  have hh : k/p < ∑ i, (m i / p + if i ∈ J then 0 else 1) := by
    have h0 := Nat.div_le_div_right (c:=p) hm₀.le
    have h2 := Nat.div_le_div_right (c:=p) hm₂.le
    have h1 := Nat.zero_le (m 1 / p)
    have h3 := Nat.zero_le (m 3 / p)
    rw [Fin.sum_univ_four]
    omega
  let φ := Int.castRingHom (ZMod p)
  obtain ⟨Q,T,hq,hd,hl,hv⟩ := FourFrob.shifted_remainder (φ ∘ t) (φ ∘ c) m
    (fun i => m i / p) (fun i => m i % p) J (N.map φ) (k / p) ht hm hr hh (contact_map φ hn)
  have hk := Nat.div_add_mod k p
  have hs : p * ((∑ i, (m i / p + if i ∈ J then 0 else 1)) - 1 - k / p) + p*(k / p) =
      p * ((∑ i, (m i / p + if i ∈ J then 0 else 1)) - 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  unfold enough at hb
  dsimp only at hb hd hl
  refine reduction_dvd _ _ φ (ZMod.ringHom_surjective φ)
    (fun x => (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp)
    (monic_denominator (φ ∘ t) m) hq hv (by omega) ?_ e 1 ?_
  · rw [degree_denominator]
    omega
  · intro i j
    rw [one_mul, ← integral_map]
    rfl

end Erdos699.Peaks.Eight
