module

public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Erdős problem 699 when the ratio n / i is bounded

This is the linear range in Edwin Jongsma's work on problem 699.
Mathlib's weak prime number theorem supplies a prime in the last n / c
positions of the row. It lies above both lower indices and both complementary
indices, so it divides the two binomial coefficients.
-/

namespace Erdos699

/-- For each fixed ratio bound `c`, the conjecture holds in all sufficiently large rows. -/
public theorem erdos699_linear_ratio_large_n_strict (c : ℕ) (hc : 1 ≤ c) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → 1 ≤ i → i < j → 2 * j ≤ n → n ≤ c * i →
      ∃ q, Nat.Prime q ∧ i < q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast (show 0 < c from hc)
  have hgap := Nat.eventually_exists_prime_mem_Ioc_sub (inv_pos.mpr hc')
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgap.natCast_atTop
  refine ⟨N, ?_⟩
  intro n i j hn _hi hij hjn hratio
  obtain ⟨p, hp, hlo, hhi⟩ := hN n hn
  have hupper : p ≤ n := by exact_mod_cast hhi
  have hwidth : (c : ℝ)⁻¹ * n ≤ (i : ℝ) := by
    rw [inv_mul_le_iff₀ hc']
    exact_mod_cast hratio
  have hlow : n - i < p := by
    have hcast : ((n - i : ℕ) : ℝ) < p := by
      rw [Nat.cast_sub (show i ≤ n by omega)]
      rw [sub_mul, one_mul] at hlo
      exact lt_of_le_of_lt (sub_le_sub_left hwidth _) hlo
    exact_mod_cast hcast
  refine ⟨p, hp, by omega, Nat.dvd_gcd ?_ ?_⟩
  · exact hp.dvd_choose (by omega) hlow hupper
  · exact hp.dvd_choose (by omega) (by omega) hupper

/-- The original threshold in the bounded-ratio range follows from the strict one. -/
public theorem erdos699_linear_ratio_large_n (c : ℕ) (hc : 1 ≤ c) :
    ∃ N1 : ℕ, ∀ n i j : ℕ, N1 ≤ n → 1 ≤ i → i < j → 2 * j ≤ n → n ≤ c * i →
      ∃ q, Nat.Prime q ∧ i ≤ q ∧ q ∣ (n.choose i).gcd (n.choose j) := by
  obtain ⟨N, hN⟩ := erdos699_linear_ratio_large_n_strict c hc
  refine ⟨N, ?_⟩
  intro n i j hn hi hij hjn hratio
  obtain ⟨p, hp, hlt, hdvd⟩ := hN n i j hn hi hij hjn hratio
  exact ⟨p, hp, hlt.le, hdvd⟩

end Erdos699
