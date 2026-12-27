module

public import Erdos699.EightShiftMass
public import Erdos699.EightSpacing

/-!
# Growth of the two factors in the unique repeated placement
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

set_option exponentiation.threshold 1000000000

/-- Part of x supported on primes at least 8 which do not divide n. -/
def outsideMass (n x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => 8 ≤ p ∧ ¬p ∣ n), p ^ x.factorization p

theorem shiftMass_dvd_outsideMass {n x : ℕ} (hx : x ≠ 0) :
    shiftMass n x ∣ outsideMass n x := by
  let d := Nat.gcd ((n-1).choose 7) x
  have hd : d ∣ x := Nat.gcd_dvd_right _ _
  have he : d.factorization ≤ x.factorization :=
    (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hx)).ne' hx).mpr hd
  have hs : d.primeFactors.filter (fun p => 8 ≤ p ∧ ¬p ∣ n) ⊆
      x.primeFactors.filter (fun p => 8 ≤ p ∧ ¬p ∣ n) :=
    filter_subset_filter _ (Nat.primeFactors_mono hd hx)
  exact dvd_trans (prod_dvd_prod_of_dvd (fun p => p ^ d.factorization p)
    (fun p => p ^ x.factorization p) (fun p _ => pow_dvd_pow p (he p)))
    (prod_dvd_prod_of_subset _ _ _ hs)

theorem outsideMass_dvd {n x : ℕ} (hx : x ≠ 0) : outsideMass n x ∣ x :=
  dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p ^ x.factorization p)
    (filter_subset (fun p => 8 ≤ p ∧ ¬p ∣ n) x.primeFactors))
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hx).symm)

/-- Absorb the absolute constant at any available height. -/
theorem shift_mass_scale {n x k : ℕ} (hn : 2^(105*(k+1)) ≤ n)
    (h : n < 2^105 * x^11) : n^k < x^(11*(k+1)) := by
  have ht := Nat.pow_lt_pow_left h (Nat.succ_ne_zero k)
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ' n k] at ht
  exact Nat.lt_of_mul_lt_mul_left (ht.trans_le (Nat.mul_le_mul_right _ hn))

private theorem lower_power {n a b : ℕ} (hab : a ≤ b) (hb : 2^b ≤ n) : 2^a ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hab).trans hb

theorem repeated_shift_mass {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    n < 2^105 * (shiftMass n j)^11 ∧ n < 2^105 * (shiftMass n (n-j))^11 := by
  have h := repeated_residues hij hj hbad hr le_rfl (by decide)
  have hn : 257 ≤ n := le_trans (by decide : 257 ≤ 2^9)
    (lower_power (by decide : 9 ≤ 100000000) (large hij hj hbad))
  refine row_shift_mass hn hij hj hbad (congrArg Quad.a h) ?_ ?_ ?_
  · rw [← Nat.mod_mod_of_dvd n (by decide : 9 ∣ 3^3), show n % 3^3 = 1 from congrArg Quad.b h]
  · rw [← Nat.mod_mod_of_dvd n (by decide : 25 ∣ 5^3), show n % 5^3 = 1 from congrArg Quad.c h]
  · exact dvd_trans (by decide : 49 ∣ 7^3) (Nat.dvd_of_mod_eq_zero (congrArg Quad.d h))

theorem repeated_shift_power {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    n^900000 < (shiftMass n j)^9900011 ∧ n^900000 < (shiftMass n (n-j))^9900011 := by
  have hn := lower_power (by decide : 105*(900000+1) ≤ 100000000) (large hij hj hbad)
  obtain ⟨h₁,h₂⟩ := repeated_shift_mass hij hj hbad hr
  exact ⟨shift_mass_scale hn h₁, shift_mass_scale hn h₂⟩

theorem repeated_outside_power {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    n^900000 < (outsideMass n j)^9900011 ∧ n^900000 < (outsideMass n (n-j))^9900011 := by
  have step {x : ℕ} (hx : 0 < x) (h : n^900000 < (shiftMass n x)^9900011) :
      n^900000 < (outsideMass n x)^9900011 := by
    have ht : 0 < outsideMass n x := Nat.pos_of_dvd_of_pos (outsideMass_dvd hx.ne') hx
    exact h.trans_le (Nat.pow_le_pow_left
      (Nat.le_of_dvd ht (shiftMass_dvd_outsideMass hx.ne')) _)
  obtain ⟨h₁,h₂⟩ := repeated_shift_power hij hj hbad hr
  exact ⟨step (by omega) h₁, step (by omega) h₂⟩

end Erdos699.Peaks.Eight
