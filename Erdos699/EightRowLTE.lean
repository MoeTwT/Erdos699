module

public import Mathlib

@[expose] public section

namespace Erdos699.Peaks.Eight

set_option exponentiation.threshold 1000000000

private theorem row_lte_degree {p c d N : ℕ} (hN : 1536 < N) (hp : p ≤ 7) (hc : c ≤ 7)
    (hn : 2 ^ N ≤ c * p ^ d) : 512 ≤ d := by
  by_contra! hd
  apply (not_lt_of_ge hn)
  calc
    c * p ^ d ≤ (2 ^ 3) * (2 ^ 3) ^ d :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = 2 ^ (3 * (d + 1)) := by rw [pow_mul, pow_succ' (2 ^ 3 : ℕ) d]
    _ < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)

private theorem row_lte_growth {d : ℕ} (hd : 512 ≤ d) : (336 * d) ^ 16 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hstep : 512 * (336 * (d + 1)) ≤ 513 * (336 * d) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 512 ^ 16 by decide)
    calc
      512 ^ 16 * (336 * (d + 1)) ^ 16 ≤ 513 ^ 16 * (336 * d) ^ 16 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hstep _
      _ ≤ (512 ^ 16 * 2) * 2 ^ d := Nat.mul_le_mul (by decide) ih
      _ = 512 ^ 16 * 2 ^ (d + 1) := by rw [mul_assoc, ← pow_succ']

private theorem row_lte_linear {p c d B : ℕ} (hp : 1 < p) (hp7 : p ≤ 7) (hodd : ¬ 2 ∣ p)
    (hc : 0 < c) (hc7 : c ≤ 7) (hd : 0 < d) (hB : 2 ^ B ∣ c * p ^ d - c) :
    2 ^ B ≤ 336 * d := by
  have h2d : 0 < 2 * d := by omega
  have hpos : 0 < p ^ (2 * d) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp h2d.ne')
  have hdiv : 2 ^ B ∣ c * (p ^ (2 * d) - 1) := by
    have hbase : 2 ^ B ∣ c * (p ^ d - 1) := by rwa [Nat.mul_sub, Nat.mul_one]
    exact hbase.trans (Nat.mul_dvd_mul_left c
      ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp).mpr (dvd_mul_left _ _)))
  have hval := (Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.mul_pos hc hpos).ne').mp hdiv
  rw [multiplicity_mul Nat.prime_two.prime
    (Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos hc hpos⟩)] at hval
  have hlte := Nat.multiplicity_pow_two_sub_one hp hodd h2d.ne' (even_two_mul d)
  have hf (x : ℕ) (hx : 0 < x) : 2 ^ multiplicity 2 x ≤ x :=
    Nat.le_of_dvd hx (pow_multiplicity_dvd _ _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
  calc
    2 ^ B * 2 ≤ 2 ^ (multiplicity 2 c + (multiplicity 2 (p ^ (2 * d) - 1) + 1)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ multiplicity 2 c * ((2 ^ multiplicity 2 (p + 1) * 2 ^ multiplicity 2 (p - 1)) *
        2 ^ multiplicity 2 (2 * d)) := by rw [hlte, pow_add, pow_add, pow_add]
    _ ≤ 7 * ((8 * 6) * (2 * d)) := Nat.mul_le_mul ((hf c hc).trans hc7)
      (Nat.mul_le_mul (Nat.mul_le_mul ((hf (p + 1) (by omega)).trans (by omega))
        ((hf (p - 1) (by omega)).trans (by omega))) (hf _ h2d))
    _ = 336 * d * 2 := by omega

theorem row_lte_bound {p c d B : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (hc : 0 < c) (hc7 : c ≤ 7) (hn : 2 ^ 100000000 ≤ c * p ^ d)
    (hB : 2 ^ B ∣ c * p ^ d - c) : (2 ^ B) ^ 16 ≤ c * p ^ d := by
  have hp7 : p ≤ 7 := by omega
  have hd := row_lte_degree (by decide : 1536 < 100000000) hp7 hc7 hn
  have hlin := row_lte_linear (by omega : 1 < p) hp7 (by omega) hc hc7 (by omega) hB
  calc
    (2 ^ B) ^ 16 ≤ (336 * d) ^ 16 := Nat.pow_le_pow_left hlin _
    _ ≤ 2 ^ d := row_lte_growth hd
    _ ≤ p ^ d := Nat.pow_le_pow_left (by omega) _
    _ ≤ c * p ^ d := Nat.le_mul_of_pos_left _ hc

end Erdos699.Peaks.Eight
