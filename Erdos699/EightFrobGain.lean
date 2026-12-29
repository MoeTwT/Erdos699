module

public import Erdos699.EightFrobProduct
import Mathlib.Tactic.Linarith

/-!
# An additive correction to any certified pair rank

The old rank function vanishes at primes no larger than k. Divide out
their new contribution before applying the existing factorial estimate.
No change to the factorial certificate is needed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight
open FourPoint Finset Real
set_option maxHeartbeats 2600000
set_option Elab.async false

theorem FourPoint.best_small (m : Fin 4 → ℕ) {k p : ℕ} (hp : 0 < p) (hk : p ≤ k) :
    best m p k = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun J _ => (min_le_right _ _).trans ?_
  let d (i : Fin 4) := m i / p + if i ∈ J then 0 else 1
  have h : (∑ i, m i) ≤ (∑ i ∈ J, m i % p) + p * ∑ i, d i := by
    rw [← Finset.sum_ite_mem_eq J (fun i => m i % p),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hr := Nat.mod_lt (m i) hp
    have he := Nat.div_add_mod (m i) p
    by_cases hi : i ∈ J <;> simp [d,hi,Nat.mul_add] <;> omega
  have hl : p*(∑ i, d i) ≤ p*((∑ i, d i)-1) + p := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  change (∑ i,m i) - ((∑ i ∈ J,m i % p)+p*((∑ i,d i)-1)+k) ≤ 0
  omega

namespace Hk

def smallFactor (m : Fin 4 → ℕ) (k : ℕ) (s : Finset ℕ) :=
  ∏ p ∈ s, p^(best m p (k % p)-2)

private theorem recover {m : Fin 4 → ℕ} {k A : ℕ} {s : Finset ℕ}
    (ha : 0 < A)
    (h : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 9 < p) → smallFactor m k t ∣ A)
    (hs : ∀ p ∈ s, p.Prime ∧ 9 < p ∧ p ≤ k) :
    ∃ B : ℕ, 0 < B ∧ A = smallFactor m k s * B ∧
      ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 9 < p) →
        (∏ p ∈ t, p^(best m p k)) ≤ B * (∏ p ∈ t, p)^2 := by
  have hs' (p) (hp : p ∈ s) : p.Prime ∧ 9 < p := ⟨(hs p hp).1,(hs p hp).2.1⟩
  obtain ⟨B,hB⟩ := h s hs'
  have hb := Nat.pos_of_mul_pos_left (hB ▸ ha : 0 < smallFactor m k s * B)
  have hd := Nat.pos_of_mul_pos_right (hB ▸ ha : 0 < smallFactor m k s * B)
  refine ⟨B,hb,hB,fun t ht => ?_⟩
  let u := t.filter (fun p => k < p)
  have hu : Disjoint s u := by
    refine disjoint_left.mpr fun p hp hpu => ?_
    exact (not_lt_of_ge (hs p hp).2.2) (mem_filter.mp hpu).2
  have hz := h (s ∪ u) (fun p hp => (mem_union.mp hp).elim (hs' p)
    (fun hpu => ht p (mem_filter.mp hpu).1))
  rw [hB,smallFactor,prod_union hu] at hz
  have hdvd : smallFactor m k u ∣ B := Nat.dvd_of_mul_dvd_mul_left hd hz
  have he : (∏ p ∈ t, p^(best m p k-2)) = smallFactor m k u := by
    unfold smallFactor u
    rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases hkp : k < p
    · rw [ite_eq_left hkp,Nat.mod_eq_of_lt hkp]
    rw [ite_eq_right hkp,best_small m (ht p hp).1.pos (le_of_not_gt hkp)]
    rfl
  have hle : (∏ p ∈ t, p^(best m p k-2)) ≤ B := he.trans_le (Nat.le_of_dvd hb hdvd)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hle)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun p hmem => ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (ht p hmem).1.pos (by omega)

theorem PairRank.with_small_primes {x y z w k r G R A : ℕ} {s : Finset ℕ}
    (hrank : PairRank x y z w k r G) (hR : r ≤ R) (ha : 0 < A)
    (h : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 9 < p) →
      smallFactor ![x*R,y*R,z*R,w*R] (k*R) t ∣ A)
    (hs : ∀ p ∈ s, p.Prime ∧ 9 < p ∧ p ≤ k*R) :
    log (smallFactor ![x*R,y*R,z*R,w*R] (k*R) s : ℝ) +
      (G:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ log (A:ℝ) := by
  obtain ⟨B,hb,he,hprod⟩ := recover ha h hs
  have hd := Nat.pos_of_mul_pos_right (he ▸ ha : 0 < smallFactor ![x*R,y*R,z*R,w*R] (k*R) s * B)
  rw [he,Nat.cast_mul _ B,Real.log_mul (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hb.ne')]
  exact add_le_add le_rfl (hrank hR hb hprod)

end Hk
end Erdos699.Peaks.Eight
