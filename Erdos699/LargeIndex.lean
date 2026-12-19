module

public import Erdos699.Split
public import Erdos699.LeeBasic
public import Erdos699.Linear

/-!
# Uniform large-index case of the Erdős–Szekeres conjecture

The split bound forces n / i to stay bounded along any sequence of
counterexamples with i tending to infinity. The weak prime number theorem
rules out a sequence with bounded n / i. No search bound on n is used.
-/

@[expose] public section
namespace Erdos699
open Filter Real

private theorem prime_count_estimate :
    ∀ᶠ i : ℕ in atTop, 96 ≤ log (i : ℝ) ∧
      (i.primeCounting : ℝ) * log (i : ℝ) ≤ 4 * (i : ℝ) := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (96 : ℝ))
  have hp := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hl, hp] with i hlog hπ
  change 96 ≤ log (i : ℝ) at hlog
  rw [Nat.floor_natCast] at hπ
  refine ⟨hlog, ((le_div_iff₀ (show 0 < log (i : ℝ) by linarith)).mp hπ).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]

private theorem log_ratio {n i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hk : k = i / 2) (hlog : 96 ≤ log (i : ℝ))
    (hπ : (i.primeCounting : ℝ) * log (i : ℝ) ≤ 4 * (i : ℝ))
    (hA : n.choose k ≤ n ^ (2 * i.primeCounting)) :
    log (n : ℝ) ≤ 32 + log (i : ℝ) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow : n ^ k ≤ n ^ (2 * i.primeCounting) * i ^ k := by
    have h := choose_mul_pow_le (i := k) (j := k) (n := n) (by omega)
    rw [Nat.choose_self, one_mul] at h
    exact h.trans (Nat.mul_le_mul hA (Nat.pow_le_pow_left (by omega) _))
  have hreal : (n : ℝ) ^ k ≤ (n : ℝ) ^ (2 * i.primeCounting) * (i : ℝ) ^ k :=
    by exact_mod_cast hpow
  have h := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at h
  push_cast at h
  have h₁ : (i : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show i ≤ 3 * k by omega)
  have h₂ : 24 * (i.primeCounting : ℝ) ≤ i := by
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg i.primeCounting : (0 : ℝ) ≤ _)]
  have h₃ : (i : ℝ) ≤ 4 * ((k : ℝ) - 2 * (i.primeCounting : ℝ)) := by linarith
  by_contra! hbad
  have hpos : 0 < (k : ℝ) - 2 * (i.primeCounting : ℝ) := by linarith
  linarith [mul_lt_mul_of_pos_left hbad hpos]

/-- All sufficiently large smaller indices work, uniformly in both n and j. -/
theorem large_index_strict :
    ∃ I : ℕ, ∀ n i j : ℕ, I ≤ i → 1 ≤ i → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  obtain ⟨c, hc⟩ := exists_nat_gt (Real.exp 32)
  have hc' : 1 ≤ c := by
    have hh : (0 : ℝ) < c := (Real.exp_pos _).trans hc
    exact_mod_cast hh
  obtain ⟨N, hN⟩ := erdos699_linear_ratio_large_n_strict c hc'
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp prime_count_estimate
  refine ⟨max 2 (max M N), ?_⟩
  intro n i j hI hi hij hj
  by_contra hbad
  obtain ⟨hlog, hπ⟩ := hM i (by omega)
  have hA := split_bound_strict (k := i / 2) hij hj (by omega) hbad
  have hr := log_ratio (by omega) (by omega) rfl hlog hπ hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hratio : n ≤ c * i := by
    have he := Real.exp_le_exp.mpr hr
    rw [Real.exp_log hn', Real.exp_add, Real.exp_log hi'] at he
    exact_mod_cast he.trans (mul_le_mul_of_nonneg_right hc.le hi'.le)
  exact hbad (hN n i j (by omega) hi hij (by omega) hratio)

/-- The original conclusion for all sufficiently large smaller indices. -/
theorem large_index :
    ∃ I : ℕ, ∀ n i j : ℕ, I ≤ i → 1 ≤ i → i < j → j ≤ n / 2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) := by
  obtain ⟨I, hI⟩ := large_index_strict
  refine ⟨I, ?_⟩
  intro n i j h hi hij hj
  obtain ⟨p, hp, hpi, hd⟩ := hI n i j h hi hij hj
  exact ⟨p, hp, hpi.le, hd⟩

end Erdos699
