module

public import Mathlib

/-! # A reciprocal bound for at most eleven distinct primes above eight

At scale 1000 each prime at least 47 costs at most 43. The ten
smaller eligible primes can add at most 502 to the total.
-/

@[expose] public section
namespace Erdos699.BlockSum
open Finset
set_option Elab.async false
set_option maxHeartbeats 2000000

private def excess (p : ℕ) := (2000 + p - 1) / p - 43

private def price (p : ℕ) := 43 + if p < 47 then excess p else 0

private theorem price_mul {p : ℕ} (hp : p.Prime) (h8 : 8 < p) :
    2000 ≤ price p * p := by
  by_cases h : p < 47
  · have table : ∀ r ∈ range 47, r.Prime → 8 < r → 2000 ≤ price r * r := by
      decide +kernel
    exact table p (mem_range.mpr h) hp h8
  rw [price, ite_eq_right h, Nat.add_zero]
  omega

private theorem price_sum {S : Finset ℕ} {q : ℕ → ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ 8 < p ∧ p ≤ q p) (hc : S.card ≤ 11) :
    (∑ p ∈ S, price p) < 1000 := by
  let A := (range 47).filter (fun p => p.Prime ∧ 8 < p)
  have ha : (∑ p ∈ A, excess p) = 502 := by decide +kernel
  have hs : S.filter (· < 47) ⊆ A := by
    intro p h
    obtain ⟨hS,hp'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr hp', (hp p hS).1, (hp p hS).2.1⟩
  have he : (∑ p ∈ S.filter (· < 47), excess p) ≤ 502 :=
    (sum_le_sum_of_subset hs).trans ha.le
  unfold price
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter]
  omega

theorem harmonic_lt {S : Finset ℕ} {m : ℕ} (hm : 0 < m) (q : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 8 < p ∧ p ≤ q p) (hc : S.card ≤ 11) :
    (∑ p ∈ S, 2 * (m / q p)) < m := by
  apply Nat.lt_of_mul_lt_mul_left (a := 1000)
  calc
    _ ≤ (∑ p ∈ S, price p) * m := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply sum_le_sum
      intro p h
      obtain ⟨hpr,h8,hq⟩ := hp p h
      have he := (price_mul hpr h8).trans (Nat.mul_le_mul_left (price p) hq)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right (m / q p) he).trans (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
    _ < 1000 * m := Nat.mul_lt_mul_of_pos_right (price_sum hp hc) hm

end Erdos699.BlockSum
