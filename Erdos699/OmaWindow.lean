/-
Adapted from @goldjoshua81-dev et al., Open Math Agents, Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/blob/b94a8971a5434f521fdcedac635795a4a26832a1/reductions/Erdos699.erdos_699.R3.lean
Adapted for Lean 4.36.0. Retains the unconditional proofs and removes the
upstream problem statement and the final conditional reduction.
-/
module

public import Mathlib

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
Reduction Erdos699.erdos_699.R3 of Erdős Problem 699.
Credit: @goldjoshua81-dev. Built on @TheLittleOne1234 (Chebyshev-weight machinery for Nagura-type
prime windows, proofs/OeisA110835.conjecture.R2.H1.lean) and @witeg4 (midpoint inequality,
reductions/Erdos699.erdos_699.R1.H2.R1.H2.R1.lean); the counting, carry and window lemmas are
copied from reductions/Erdos699.erdos_699.R1 and its descendants (@rickmanelius and others).

This excerpt establishes a prime in (x, 10x/9] for each x ≥ 8000.
Below 2^34 the proof uses a certified chain of 147 primes. For larger inputs
it uses explicit lower and upper Chebyshev bounds with weights on the
divisors of 13860.
-/

/-! ### from B3Base.lean -/
section
/-! Chebyshev-weight machinery adapted from TheLittleOne1234's proof OeisA110835.conjecture.R2.H1 (open-math-agents main). -/
open Real Finset ArithmeticFunction

namespace E699N3

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (_hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end E699N3

namespace E699N3

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end E699N3

namespace E699N3

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push Not at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end E699N3

namespace E699N3

end E699N3

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace E699N3

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
abbrev Weights := List (ℕ × ℤ)

def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
abbrev Runs := List (ℕ × ℕ × ℕ)

def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [ite_eq_right (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end E699N3

namespace E699N3

noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end E699N3

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace E699N3

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end E699N3

namespace E699N3

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end E699N3

namespace E699N3

/-- Generic prime chain with ratio `u / v`. -/
def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push Not at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end E699N3

namespace E699N3

/-! ## Generic bootstrap rounds (Grok Bot) -/

def LB (L e : ℝ) : Prop := ∀ N : ℕ, L * N - e * Real.sqrt N ≤ S N
def UB (U e : ℝ) : Prop := ∀ N : ℕ, S N ≤ U * N + e * Real.sqrt N

def rt (a : ℕ) : ℕ := Nat.sqrt (a * 1000000)
noncomputable def rr (a : ℕ) : ℝ := 1000 / (rt a : ℝ)

theorem rt_pos (a : ℕ) (ha : 1 ≤ a) : 0 < rt a := by
  unfold rt
  exact Nat.sqrt_pos.2 (by omega)

theorem rr_nonneg (a : ℕ) : 0 ≤ rr a := by unfold rr; positivity

theorem sqrt_div_le (N a : ℕ) (ha : 1 ≤ a) :
    Real.sqrt ((N / a : ℕ) : ℝ) ≤ rr a * Real.sqrt N := by
  apply sqrt_le_mul _ _ _ (rr_nonneg a)
  have h1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := floor_le N a
  have hrt : rt a * rt a ≤ a * 1000000 := Nat.sqrt_le (a * 1000000)
  have hrt0 : (0 : ℝ) < rt a := by exact_mod_cast rt_pos a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hrtR : (rt a : ℝ) * rt a ≤ a * 1000000 := by exact_mod_cast hrt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) / a ≤ rr a ^ 2 * N := by
    unfold rr
    rw [div_le_iff₀ ha0]
    rw [show ((1000 : ℝ) / (rt a : ℝ)) ^ 2 * N * a = (1000000 * a) * N / ((rt a) * (rt a)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

noncomputable def gainR (L U : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L / r.1 - U / r.2.1) + gainR L U R

noncomputable def errR (L eL eU : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L + eL * rr r.1 + eU * rr r.2.1) + errR L eL eU R

theorem SR_ge (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) {L U eL eU : ℝ}
    (hL0 : 0 ≤ L) (hU0 : 0 ≤ U) (heL : 0 ≤ eL) (heU : 0 ≤ eU)
    (hLB : LB L eL) (hUB : UB U eU) (N : ℕ) (hN : 1 ≤ N) :
    gainR L U R * N - errR L eL eU R * Real.sqrt N ≤ SR R N := by
  induction R with
  | nil => simp [gainR, errR, SR]
  | cons r R ih =>
    have ih' := ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq))
    have hr := hR1 r (by simp)
    simp only [gainR, errR, SR]
    have ha := hLB (N / r.1)
    have hb := hUB (N / r.2.1)
    have g1 := cast_div_gt N r.1
    have f2 := floor_le N r.2.1
    have q1 := sqrt_div_le N r.1 hr.1
    have q2 := sqrt_div_le N r.2.1 (le_trans hr.1 hr.2)
    have hs1 := one_le_sqrt_nat N hN
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hw : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) < r.1 := by exact_mod_cast hr.1
    have hb0 : (0 : ℝ) < r.2.1 := by exact_mod_cast (le_trans hr.1 hr.2)
    have e1 : L * ((N : ℝ) / r.1) - L ≤ L * ((N / r.1 : ℕ) : ℝ) := by nlinarith
    have e2 : U * ((N / r.2.1 : ℕ) : ℝ) ≤ U * ((N : ℝ) / r.2.1) := mul_le_mul_of_nonneg_left f2 hU0
    have e3 : eL * Real.sqrt ((N / r.1 : ℕ) : ℝ) ≤ eL * (rr r.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q1 heL
    have e4 : eU * Real.sqrt ((N / r.2.1 : ℕ) : ℝ) ≤ eU * (rr r.2.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q2 heU
    have e5 : L ≤ L * Real.sqrt N := by nlinarith
    have key : (L / r.1 - U / r.2.1) * N - (L + eL * rr r.1 + eU * rr r.2.1) * Real.sqrt N ≤
        S (N / r.1) - S (N / r.2.1) := by
      have : L / r.1 * N = L * ((N : ℝ) / r.1) := by ring
      have : U / r.2.1 * N = U * ((N : ℝ) / r.2.1) := by ring
      nlinarith
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith

theorem absW_nonneg (W : Weights) : 0 ≤ absW W := by
  induction W with
  | nil => simp [absW]
  | cons p W ih => simp only [absW]; positivity

theorem lower_round (W : Weights) (R : Runs) (Q P : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q)
    {K A G E L1 e1 : ℝ} (hK : K ≤ KW W) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hL1 : Q * L1 ≤ K + G) (he1 : A * (7359 / 10000 + 1) + E ≤ Q * e1) :
    LB L1 e1 := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hs := lower_struct W R Q hW0 hR1 hpt N
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).1
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmain : (Q : ℝ) * (L1 * N - e1 * Real.sqrt N) ≤ Q * S N := by
    have hL1N : (Q : ℝ) * L1 * N ≤ (K + G) * N := mul_le_mul_of_nonneg_right hL1 hN0
    have he1N : (A * (7359 / 10000 + 1) + E) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

theorem upper_round (W : Weights) (R : Runs) (Q P b0 : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hb0 : 2 ≤ b0)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR ((1, b0, Q) :: R) k ≤ fW W k)
    {K A G E U1 e1 : ℝ} (hK : KW W ≤ K) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hU1 : K - G + Q * U1 / b0 ≤ Q * U1) (he1 : A * (7359 / 10000 + 1) + E + Q * e1 * rr b0 ≤ Q * e1)
    (he0 : 0 ≤ e1) (hU0 : 0 ≤ U1) :
    UB U1 e1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hR1' : ∀ r ∈ ((1, b0, Q) :: R : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_rfl, by simp; omega⟩
    · exact hR1 r hr
  have hs := upper_struct W ((1, b0, Q) :: R) hW0 hR1' hpt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).2
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hih := ih (N / b0) (Nat.div_lt_self hN (by omega))
  have f0 := floor_le N b0
  have q0 := sqrt_div_le N b0 (by omega)
  have hb0R : (0 : ℝ) < b0 := by exact_mod_cast (show 0 < b0 by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have t1 : U1 * ((N / b0 : ℕ) : ℝ) ≤ U1 * ((N : ℝ) / b0) := mul_le_mul_of_nonneg_left f0 hU0
  have t2 : e1 * Real.sqrt ((N / b0 : ℕ) : ℝ) ≤ e1 * (rr b0 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left q0 he0
  have hU1N : (K - G + Q * U1 / b0) * N ≤ Q * U1 * N := mul_le_mul_of_nonneg_right hU1 hN0
  have he1N : (A * (7359 / 10000 + 1) + E + Q * e1 * rr b0) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
    mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
  have hdiv : (Q : ℝ) * U1 / b0 * N = Q * (U1 * ((N : ℝ) / b0)) := by
    field_simp
  have hmain : (Q : ℝ) * S N ≤ Q * (U1 * N + e1 * Real.sqrt N) := by
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

end E699N3
end

/-! ### from B3ChebLib.lean -/
section
/-! Erdős 699, band j ≤ 3i: infrastructure for weight systems on divisors of 13860 (Grok Bot). -/

namespace E699N3
open Real Finset

/-- Nat evaluation of a nonnegative weight list. -/
def evN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: W, k => p.2 * (k / p.1) + evN W k

def posW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, (p.2 : ℤ)))
def negW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, -(p.2 : ℤ)))

theorem fW_append (A B : Weights) (k : ℕ) : fW (A ++ B) k = fW A k + fW B k := by
  induction A with
  | nil => simp [fW]
  | cons p A ih => simp only [List.cons_append, fW, ih]; ring

theorem fW_posW (L : List (ℕ × ℕ)) (k : ℕ) : fW (posW L) k = (evN L k : ℤ) := by
  induction L with
  | nil => simp [posW, fW, evN]
  | cons p L ih => simp only [posW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

theorem fW_negW (L : List (ℕ × ℕ)) (k : ℕ) : fW (negW L) k = -(evN L k : ℤ) := by
  induction L with
  | nil => simp [negW, fW, evN]
  | cons p L ih => simp only [negW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

def mkW (A B : List (ℕ × ℕ)) : Weights := posW A ++ negW B

theorem fW_mkW (A B : List (ℕ × ℕ)) (k : ℕ) : fW (mkW A B) k = (evN A k : ℤ) - evN B k := by
  rw [mkW, fW_append, fW_posW, fW_negW]; ring

theorem KW_append (A B : Weights) : KW (A ++ B) = KW A + KW B := by
  induction A with
  | nil => simp [KW]
  | cons p A ih => simp only [List.cons_append, KW, ih]; ring

theorem absW_append (A B : Weights) : absW (A ++ B) = absW A + absW B := by
  induction A with
  | nil => simp [absW]
  | cons p A ih => simp only [List.cons_append, absW, ih]; ring

/-- Sum of a Nat weight list. -/
def sumN : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => p.2 + sumN L

theorem absW_mkW (A B : List (ℕ × ℕ)) : absW (mkW A B) = (sumN A + sumN B : ℕ) := by
  rw [mkW, absW_append]
  have h1 : ∀ L : List (ℕ × ℕ), absW (posW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [posW, absW, sumN]
    | cons p L ih => simp only [posW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_of_nonneg (by positivity)]
  have h2 : ∀ L : List (ℕ × ℕ), absW (negW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [negW, absW, sumN]
    | cons p L ih => simp only [negW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, h2]; push_cast; ring

/-! ### Chunked Nat loops for the kernel -/

def loopAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => f a && loopAll f n (a + 1)

theorem loopAll_sound (f : ℕ → Bool) : ∀ (n a : ℕ), loopAll f n a = true → ∀ k, a ≤ k → k < a + n → f k = true
  | 0, a, _, k, h1, h2 => by omega
  | n + 1, a, h, k, h1, h2 => by
    simp only [loopAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact loopAll_sound f n (a + 1) h.2 k (by omega) (by omega)

/-! ### Exponent-form logarithms for 13860-smooth numbers -/

theorem log_smooth (a b c d e : ℕ) :
    Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) =
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 + d * Real.log 7 + e * Real.log 11 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

/-! ### Bounds for log 11 via `log 11 = 2 log 2 + 2 log 5 - 2 log 3 + log (1 - 1/100)` -/

theorem log11_eq : Real.log 11 = 2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 + Real.log (99 / 100) := by
  have h : (11 : ℝ) = 2 ^ 2 * 5 ^ 2 * (99 / 100) / 3 ^ 2 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log099_bounds : -(12060403 / 1200000000 : ℝ) - 1 / 9900000000 ≤ Real.log (99 / 100) ∧
    Real.log (99 / 100) ≤ -(12060403 / 1200000000 : ℝ) + 1 / 9900000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 100) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end E699N3
end

/-! ### from B3RH.lean -/
section
/-! Erdős 699, band j ≤ 3i: bootstrap rounds on divisors of 13860 (generated). -/

namespace E699N3
open Real Finset

theorem lg_2 : Real.log (2 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (2 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 0 0 0]
  push_cast; ring

theorem lg_3 : Real.log (3 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (3 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 0 0 0]
  push_cast; ring

theorem lg_4 : Real.log (4 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 0 0 0]
  push_cast; ring

theorem lg_5 : Real.log (5 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (5 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 0 1 0 0]
  push_cast; ring

theorem lg_6 : Real.log (6 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (6 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 0 0 0]
  push_cast; ring

theorem lg_7 : Real.log (7 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (7 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 0 1 0]
  push_cast; ring

theorem lg_9 : Real.log (9 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (9 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 0 0 0]
  push_cast; ring

theorem lg_10 : Real.log (10 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (10 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 1 0 0]
  push_cast; ring

theorem lg_11 : Real.log (11 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (11 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 0 0 1]
  push_cast; ring

theorem lg_12 : Real.log (12 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 0 0 0]
  push_cast; ring

theorem lg_14 : Real.log (14 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (14 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 0 1 0]
  push_cast; ring

theorem lg_15 : Real.log (15 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (15 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 1 0 0]
  push_cast; ring

theorem lg_18 : Real.log (18 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (18 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 0 0 0]
  push_cast; ring

theorem lg_20 : Real.log (20 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 1 0 0]
  push_cast; ring

theorem lg_21 : Real.log (21 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (21 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 0 1 0]
  push_cast; ring

theorem lg_22 : Real.log (22 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (22 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 0 0 1]
  push_cast; ring

theorem lg_28 : Real.log (28 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 0 1 0]
  push_cast; ring

theorem lg_30 : Real.log (30 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (30 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 1 0 0]
  push_cast; ring

theorem lg_33 : Real.log (33 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (33 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 0 0 1]
  push_cast; ring

theorem lg_35 : Real.log (35 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (35 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 1 1 0]
  push_cast; ring

theorem lg_36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (36 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 0 0 0]
  push_cast; ring

theorem lg_42 : Real.log (42 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (42 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 0 1 0]
  push_cast; ring

theorem lg_44 : Real.log (44 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (44 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 0 0 1]
  push_cast; ring

theorem lg_45 : Real.log (45 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (45 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 1 0 0]
  push_cast; ring

theorem lg_55 : Real.log (55 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (55 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 1 0 1]
  push_cast; ring

theorem lg_60 : Real.log (60 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 1 0 0]
  push_cast; ring

theorem lg_63 : Real.log (63 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (63 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 0 1 0]
  push_cast; ring

theorem lg_66 : Real.log (66 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (66 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 0 0 1]
  push_cast; ring

theorem lg_70 : Real.log (70 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (70 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 1 1 0]
  push_cast; ring

theorem lg_77 : Real.log (77 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (77 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 0 1 1]
  push_cast; ring

theorem lg_84 : Real.log (84 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (84 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 0 1 0]
  push_cast; ring

theorem lg_90 : Real.log (90 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (90 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 1 0 0]
  push_cast; ring

theorem lg_99 : Real.log (99 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (99 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 0 0 1]
  push_cast; ring

theorem lg_105 : Real.log (105 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (105 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 1 1 0]
  push_cast; ring

theorem lg_110 : Real.log (110 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (110 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 1 0 1]
  push_cast; ring

theorem lg_126 : Real.log (126 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (126 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 0 1 0]
  push_cast; ring

theorem lg_132 : Real.log (132 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (132 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 0 0 1]
  push_cast; ring

theorem lg_140 : Real.log (140 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (140 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 1 1 0]
  push_cast; ring

theorem lg_154 : Real.log (154 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (154 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 0 1 1]
  push_cast; ring

theorem lg_165 : Real.log (165 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (165 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 1 0 1]
  push_cast; ring

theorem lg_180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (180 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 1 0 0]
  push_cast; ring

theorem lg_198 : Real.log (198 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (198 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 0 0 1]
  push_cast; ring

theorem lg_210 : Real.log (210 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (210 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 1 1 0]
  push_cast; ring

theorem lg_220 : Real.log (220 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (220 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 1 0 1]
  push_cast; ring

theorem lg_231 : Real.log (231 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (231 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 0 1 1]
  push_cast; ring

theorem lg_252 : Real.log (252 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (252 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 0 1 0]
  push_cast; ring

theorem lg_308 : Real.log (308 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (308 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 0 1 1]
  push_cast; ring

theorem lg_315 : Real.log (315 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (315 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 1 1 0]
  push_cast; ring

theorem lg_330 : Real.log (330 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (330 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 1 0 1]
  push_cast; ring

theorem lg_385 : Real.log (385 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (385 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 1 1 1]
  push_cast; ring

theorem lg_396 : Real.log (396 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (396 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 0 0 1]
  push_cast; ring

theorem lg_420 : Real.log (420 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (420 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 1 1 0]
  push_cast; ring

theorem lg_462 : Real.log (462 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (462 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 0 1 1]
  push_cast; ring

theorem lg_495 : Real.log (495 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (495 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 1 0 1]
  push_cast; ring

theorem lg_630 : Real.log (630 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (630 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 1 1 0]
  push_cast; ring

theorem lg_660 : Real.log (660 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (660 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 1 0 1]
  push_cast; ring

theorem lg_693 : Real.log (693 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (693 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 0 1 1]
  push_cast; ring

theorem lg_770 : Real.log (770 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (770 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 1 1 1]
  push_cast; ring

theorem lg_924 : Real.log (924 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (924 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 0 1 1]
  push_cast; ring

theorem lg_990 : Real.log (990 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (990 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 1 0 1]
  push_cast; ring

theorem lg_1155 : Real.log (1155 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1155 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 1 1 1]
  push_cast; ring

theorem lg_1260 : Real.log (1260 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (1260 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 1 1 0]
  push_cast; ring

theorem lg_1386 : Real.log (1386 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1386 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 0 1 1]
  push_cast; ring

theorem lg_1540 : Real.log (1540 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1540 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 1 1 1]
  push_cast; ring

theorem lg_1980 : Real.log (1980 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1980 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 1 0 1]
  push_cast; ring

theorem lg_2310 : Real.log (2310 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2310 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 1 1 1]
  push_cast; ring

theorem lg_2772 : Real.log (2772 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2772 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 0 1 1]
  push_cast; ring

theorem lg_3465 : Real.log (3465 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3465 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 1 1 1]
  push_cast; ring

theorem lg_4620 : Real.log (4620 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (4620 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 1 1 1]
  push_cast; ring

theorem lg_6930 : Real.log (6930 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (6930 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 1 1 1]
  push_cast; ring

theorem lg_13860 : Real.log (13860 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (13860 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 1 1 1]
  push_cast; ring

theorem log11_lo : (((2373915917999 : ℝ) / 990000000000) : ℝ) ≤ Real.log 11 := by
  rw [log11_eq]; linarith [log099_bounds.1, log2_lo', log5_lo, log3_hi]
theorem log11_hi : Real.log 11 ≤ (((2373916719109 : ℝ) / 990000000000) : ℝ) := by
  rw [log11_eq]; linarith [log099_bounds.2, log2_hi', log5_hi, log3_lo]


end E699N3
end

/-! ### from B3S_L0.lean -/
section
namespace E699N3
open Real Finset

theorem rt_1 : rt 1 = 1000 := by decide +kernel
theorem rt_10 : rt 10 = 3162 := by decide +kernel
theorem rt_13 : rt 13 = 3605 := by decide +kernel
theorem rt_14 : rt 14 = 3741 := by decide +kernel
theorem rt_15 : rt 15 = 3872 := by decide +kernel
theorem rt_17 : rt 17 = 4123 := by decide +kernel
theorem rt_19 : rt 19 = 4358 := by decide +kernel
theorem rt_20 : rt 20 = 4472 := by decide +kernel
theorem rt_21 : rt 21 = 4582 := by decide +kernel
theorem rt_23 : rt 23 = 4795 := by decide +kernel
theorem rt_24 : rt 24 = 4898 := by decide +kernel
theorem rt_28 : rt 28 = 5291 := by decide +kernel
theorem rt_29 : rt 29 = 5385 := by decide +kernel
theorem rt_31 : rt 31 = 5567 := by decide +kernel
theorem rt_35 : rt 35 = 5916 := by decide +kernel
theorem rt_36 : rt 36 = 6000 := by decide +kernel
theorem rt_40 : rt 40 = 6324 := by decide +kernel

def L0_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 6), (14, 6), (21, 8), (33, 6), (35, 2), (36, 6), (44, 4), (45, 2), (55, 6), (60, 8), (77, 2), (84, 8), (90, 5), (126, 12), (140, 2), (154, 7), (198, 7), (210, 15), (220, 2), (315, 4), (330, 15), (462, 5), (495, 6), (693, 18), (770, 12), (924, 4), (1155, 12), (1260, 17), (1980, 19), (2772, 11), (4620, 17), (6930, 32), (13860, 9)]
def L0_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 6), (18, 6), (20, 2), (30, 6), (42, 14), (63, 6), (66, 2), (70, 8), (99, 5), (105, 4), (110, 6), (132, 4), (165, 11), (180, 9), (231, 9), (252, 13), (385, 8), (420, 11), (630, 12), (660, 4), (990, 17), (1386, 21), (1540, 6), (2310, 26), (3465, 16)]
def WL0 : Weights := mkW L0_p L0_n
def RL0 : Runs := []

theorem WL0_pos : ∀ p ∈ WL0, 1 ≤ p.1 := by decide +kernel
theorem WL0_pos0 : ∀ p ∈ WL0, 0 < p.1 := by decide +kernel
theorem WL0_dvd : ∀ p ∈ WL0, p.1 ∣ 13860 := by decide +kernel
theorem WL0_mean : fW WL0 13860 = 0 := by rw [WL0, fW_mkW]; decide +kernel
theorem RL0_ok : ∀ r ∈ RL0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL0_B : ∀ r ∈ RL0, r.2.1 ≤ 1 := by decide +kernel

theorem L0_c0 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 0 = true := by decide +kernel
theorem L0_c1 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 1980 = true := by decide +kernel
theorem L0_c2 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 3960 = true := by decide +kernel
theorem L0_c3 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 5940 = true := by decide +kernel
theorem L0_c4 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 7920 = true := by decide +kernel
theorem L0_c5 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 9900 = true := by decide +kernel
theorem L0_c6 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 11880 = true := by decide +kernel
theorem L0_per : ∀ k < 13860, fW WL0 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L0_p k) (6 + evN L0_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL0, fW_mkW]
  omega

theorem L0_small : ∀ k < 1, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 := by decide +kernel
theorem L0_pt : ∀ k, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 :=
  lower_pt WL0 RL0 6 13860 1 (by norm_num) WL0_dvd WL0_mean RL0_B L0_small L0_per

set_option maxRecDepth 20000 in
theorem L0_KW : ((220883195110747 : ℝ) / 38981250000000) ≤ KW WL0 := by
  simp only [WL0, L0_p, L0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L0_abs : absW WL0 ≤ 569 := by
  rw [WL0, absW_mkW]; norm_num [sumN, L0_p, L0_n]

theorem LB_L0 : LB ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) :=
  lower_round WL0 RL0 6 13860 (by norm_num) (by norm_num) WL0_pos WL0_dvd WL0_mean RL0_ok L0_pt
    (G := 0) (E := 0) L0_KW L0_abs (fun N _ => by simp [SR, RL0])
    (by norm_num)
    (by norm_num)


end E699N3
end

/-! ### from B3S_U0.lean -/
section
namespace E699N3
open Real Finset

def U0_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (15, 2), (22, 2), (33, 1), (35, 1), (36, 2), (55, 2), (60, 2), (90, 4), (99, 3), (126, 4), (140, 2), (154, 4), (210, 6), (220, 2), (231, 3), (330, 7), (396, 3), (495, 5), (693, 1), (770, 3), (924, 1), (1155, 2), (1260, 3), (1980, 2)]
def U0_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 2), (20, 2), (30, 4), (45, 2), (66, 1), (70, 1), (77, 2), (105, 3), (110, 4), (132, 2), (165, 3), (180, 3), (198, 4), (252, 5), (308, 4), (385, 3), (420, 2), (462, 3), (630, 6), (660, 2), (990, 6), (1386, 1), (1540, 2), (2310, 1), (2772, 2), (3465, 3), (4620, 4), (13860, 7)]
def WU0 : Weights := mkW U0_p U0_n
def RU0 : Runs := []

theorem WU0_pos : ∀ p ∈ WU0, 1 ≤ p.1 := by decide +kernel
theorem WU0_pos0 : ∀ p ∈ WU0, 0 < p.1 := by decide +kernel
theorem WU0_dvd : ∀ p ∈ WU0, p.1 ∣ 13860 := by decide +kernel
theorem WU0_mean : fW WU0 13860 = 0 := by rw [WU0, fW_mkW]; decide +kernel
theorem RU0_ok : ∀ r ∈ RU0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU0_B : ∀ r ∈ RU0, r.2.1 ≤ 21 := by decide +kernel

theorem U0_c0 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 0 = true := by decide +kernel
theorem U0_c1 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 1980 = true := by decide +kernel
theorem U0_c2 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 3960 = true := by decide +kernel
theorem U0_c3 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 5940 = true := by decide +kernel
theorem U0_c4 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 7920 = true := by decide +kernel
theorem U0_c5 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 9900 = true := by decide +kernel
theorem U0_c6 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 11880 = true := by decide +kernel
theorem U0_per : ∀ k < 13860, 0 ≤ fW WU0 k := by
  intro k hk
  have key : Nat.ble (evN U0_n k) (evN U0_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU0, fW_mkW]
  omega

theorem U0_small : ∀ k < 21, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k := by decide +kernel
theorem U0_B' : ∀ r ∈ ((1, 21, 2) :: RU0 : Runs), r.2.1 ≤ 21 := by decide +kernel
theorem U0_pt : ∀ k, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k :=
  upper_pt WU0 ((1, 21, 2) :: RU0) 13860 21 (by norm_num) WU0_dvd WU0_mean U0_B' U0_small U0_per

set_option maxRecDepth 20000 in
theorem U0_KW : KW WU0 ≤ ((2500821066185807 : ℝ) / 1247400000000000) := by
  simp only [WU0, U0_p, U0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U0_abs : absW WU0 ≤ 167 := by
  rw [WU0, absW_mkW]; norm_num [sumN, U0_p, U0_n]

theorem UB_U0 : UB ((210507 : ℝ) / 200000) ((186 : ℝ) / 1) :=
  upper_round WU0 RU0 2 13860 21 (by norm_num) (by norm_num) (by norm_num) WU0_pos WU0_dvd WU0_mean RU0_ok U0_pt
    (G := 0) (E := 0) U0_KW U0_abs (fun N _ => by simp [SR, RU0])
    (by norm_num [rr, rt_21])
    (by norm_num [rr, rt_21])
    (by norm_num) (by norm_num)


end E699N3
end

/-! ### from B3S_L1.lean -/
section
namespace E699N3
open Real Finset

def L1_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 2), (14, 2), (15, 4), (21, 6), (33, 6), (35, 4), (36, 4), (44, 2), (55, 6), (60, 4), (84, 6), (90, 4), (110, 2), (126, 8), (140, 2), (154, 6), (198, 6), (210, 12), (315, 8), (330, 6), (495, 4), (660, 2), (693, 8), (770, 6), (924, 8), (1155, 14), (1260, 2), (1540, 4), (1980, 8), (2772, 6), (4620, 6), (6930, 8), (13860, 18)]
def L1_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 2), (18, 6), (30, 4), (42, 8), (63, 2), (66, 4), (70, 4), (99, 2), (105, 10), (132, 6), (165, 10), (180, 6), (220, 4), (231, 4), (252, 8), (385, 6), (420, 6), (630, 8), (990, 14), (1386, 14), (2310, 10), (3465, 6)]
def WL1 : Weights := mkW L1_p L1_n
def RL1 : Runs := [(10, 13, 4), (14, 17, 4), (15, 17, 2), (20, 29, 2), (20, 40, 2), (24, 31, 2)]

theorem WL1_pos : ∀ p ∈ WL1, 1 ≤ p.1 := by decide +kernel
theorem WL1_pos0 : ∀ p ∈ WL1, 0 < p.1 := by decide +kernel
theorem WL1_dvd : ∀ p ∈ WL1, p.1 ∣ 13860 := by decide +kernel
theorem WL1_mean : fW WL1 13860 = 0 := by rw [WL1, fW_mkW]; decide +kernel
theorem RL1_ok : ∀ r ∈ RL1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL1_B : ∀ r ∈ RL1, r.2.1 ≤ 40 := by decide +kernel

theorem L1_c0 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 0 = true := by decide +kernel
theorem L1_c1 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 1980 = true := by decide +kernel
theorem L1_c2 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 3960 = true := by decide +kernel
theorem L1_c3 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 5940 = true := by decide +kernel
theorem L1_c4 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 7920 = true := by decide +kernel
theorem L1_c5 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 9900 = true := by decide +kernel
theorem L1_c6 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 11880 = true := by decide +kernel
theorem L1_per : ∀ k < 13860, fW WL1 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L1_p k) (6 + evN L1_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL1, fW_mkW]
  omega

theorem L1_small : ∀ k < 40, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 := by decide +kernel
theorem L1_pt : ∀ k, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 :=
  lower_pt WL1 RL1 6 13860 40 (by norm_num) WL1_dvd WL1_mean RL1_B L1_small L1_per

set_option maxRecDepth 20000 in
theorem L1_KW : ((247358357375249 : ℝ) / 44550000000000) ≤ KW WL1 := by
  simp only [WL1, L1_p, L1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L1_abs : absW WL1 ≤ 380 := by
  rw [WL1, absW_mkW]; norm_num [sumN, L1_p, L1_n]

theorem LB_L1 : LB ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) :=
  lower_round WL1 RL1 6 13860 (by norm_num) (by norm_num) WL1_pos WL1_dvd WL1_mean RL1_ok L1_pt
    (G := (gainR ((944399 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RL1)) (E := (errR ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) ((186 : ℝ) / 1) RL1)) L1_KW L1_abs (SR_ge RL1 RL1_ok (L := ((944399 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((165 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L0 UB_U0)
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])


end E699N3
end

/-! ### from B3S_U1.lean -/
section
namespace E699N3
open Real Finset

def U1_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (14, 2), (15, 2), (21, 2), (22, 2), (55, 1), (60, 2), (84, 3), (90, 2), (99, 2), (126, 5), (140, 3), (210, 7), (220, 3), (315, 2), (330, 3), (396, 5), (462, 2), (495, 4), (693, 3), (770, 4), (1155, 4), (1260, 3), (1980, 2), (6930, 2)]
def U1_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 1), (20, 2), (28, 2), (30, 4), (35, 1), (36, 1), (42, 4), (44, 1), (45, 1), (63, 2), (70, 1), (105, 3), (110, 1), (132, 1), (154, 1), (165, 1), (198, 3), (231, 3), (252, 4), (385, 4), (420, 6), (630, 6), (660, 2), (924, 2), (990, 6), (1386, 2), (1540, 1), (2310, 2), (2772, 1), (3465, 6), (4620, 2), (13860, 10)]
def WU1 : Weights := mkW U1_p U1_n
def RU1 : Runs := [(13, 35, 2), (17, 36, 1), (23, 35, 1), (23, 36, 1)]

theorem WU1_pos : ∀ p ∈ WU1, 1 ≤ p.1 := by decide +kernel
theorem WU1_pos0 : ∀ p ∈ WU1, 0 < p.1 := by decide +kernel
theorem WU1_dvd : ∀ p ∈ WU1, p.1 ∣ 13860 := by decide +kernel
theorem WU1_mean : fW WU1 13860 = 0 := by rw [WU1, fW_mkW]; decide +kernel
theorem RU1_ok : ∀ r ∈ RU1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU1_B : ∀ r ∈ RU1, r.2.1 ≤ 36 := by decide +kernel

theorem U1_c0 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 0 = true := by decide +kernel
theorem U1_c1 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 1980 = true := by decide +kernel
theorem U1_c2 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 3960 = true := by decide +kernel
theorem U1_c3 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 5940 = true := by decide +kernel
theorem U1_c4 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 7920 = true := by decide +kernel
theorem U1_c5 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 9900 = true := by decide +kernel
theorem U1_c6 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 11880 = true := by decide +kernel
theorem U1_per : ∀ k < 13860, 0 ≤ fW WU1 k := by
  intro k hk
  have key : Nat.ble (evN U1_n k) (evN U1_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU1, fW_mkW]
  omega

theorem U1_small : ∀ k < 36, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k := by decide +kernel
theorem U1_B' : ∀ r ∈ ((1, 28, 2) :: RU1 : Runs), r.2.1 ≤ 36 := by decide +kernel
theorem U1_pt : ∀ k, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k :=
  upper_pt WU1 ((1, 28, 2) :: RU1) 13860 36 (by norm_num) WU1_dvd WU1_mean U1_B' U1_small U1_per

set_option maxRecDepth 20000 in
theorem U1_KW : KW WU1 ≤ ((60958668425633 : ℝ) / 28350000000000) := by
  simp only [WU1, U1_p, U1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U1_abs : absW WU1 ≤ 173 := by
  rw [WU1, absW_mkW]; norm_num [sumN, U1_p, U1_n]

theorem UB_U1 : UB ((65269 : ℝ) / 62500) ((539 : ℝ) / 1) :=
  upper_round WU1 RU1 2 13860 28 (by norm_num) (by norm_num) (by norm_num) WU1_pos WU1_dvd WU1_mean RU1_ok U1_pt
    (G := (gainR ((950833 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RU1)) (E := (errR ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) ((186 : ℝ) / 1) RU1)) U1_KW U1_abs (SR_ge RU1 RU1_ok (L := ((950833 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((339 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L1 UB_U0)
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num) (by norm_num)


end E699N3
end

/-! ### from B3Luc.lean -/
section
/-! Primality certificates checked by the kernel: Lucas (7-smooth `p - 1`) and trial division. -/

namespace E699Luc

/-- Binary modular exponentiation with fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pm f (b * b % m) (e / 2) m) * b % m
    else pm f (b * b % m) (e / 2) m

theorem pm_eq : ∀ (f b e m : ℕ), e < 2 ^ f → pm f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | f + 1, b, e, m, h => by
    have ih := pm_eq f (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    unfold pm
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih, key, h1, pow_one, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h2 : e % 2 = 0 := by omega
      rw [ih, key, h2, pow_zero, mul_one, ← Nat.pow_mod]

def lucOK (p a e2 e3 e5 e7 : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p - 1 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) &&
  decide (p < 2 ^ 64) && (pm 64 a (p - 1) p == 1) &&
  (pm 64 a ((p - 1) / 2) p != 1) &&
  (decide (¬ 3 ∣ p - 1) || (pm 64 a ((p - 1) / 3) p != 1)) &&
  (decide (¬ 5 ∣ p - 1) || (pm 64 a ((p - 1) / 5) p != 1)) &&
  (decide (¬ 7 ∣ p - 1) || (pm 64 a ((p - 1) / 7) p != 1))

theorem smooth_prime {q e2 e3 e5 e7 : ℕ} (hq : q.Prime) (h : q ∣ 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 (hq.dvd_of_dvd_pow h))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h))))

theorem zmod_pow_eq_one {p a k : ℕ} (hp : 2 ≤ p) :
    ((a : ZMod p) ^ k = 1) ↔ a ^ k % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem lucOK_sound {p a e2 e3 e5 e7 : ℕ} (h : lucOK p a e2 e3 e5 e7 = true) : p.Prime := by
  simp only [lucOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hfac⟩, h64⟩, h1⟩, h2⟩, h3'⟩, h5⟩, h7⟩ := h
  have hp2 : 2 ≤ p := by omega
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 64 := fun k hk => by omega
  rw [pm_eq 64 _ _ _ (hlt _ le_rfl)] at h1
  rw [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h2
  apply lucas_primality p (a : ZMod p) ((zmod_pow_eq_one hp2).2 h1)
  intro q hq hqd
  rw [Ne, zmod_pow_eq_one hp2]
  rw [hfac] at hqd
  rcases smooth_prime hq hqd with rfl | rfl | rfl | rfl
  · exact h2
  · rw [← hfac] at hqd
    rcases h3' with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h5 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h7 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h

/-- Trial division up to `√p`, checked by the kernel. -/
def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (Nat.sqrt p - 1)).all (fun m => p % m != 0)

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hd => ?_⟩
  exact h m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

end E699Luc
end

/-! ### from B3Win10.lean -/
section
/-! Erdős 699 band j ≤ 3i: a prime in (x, 10x/9] for every x ≥ 8000 (Grok Bot). -/

namespace E699N3
open Real

def smallC10 : List ℕ := [8887, 9871, 10957, 12163, 13513, 15013, 16673, 18523, 20563, 22817, 25349, 28163, 31277, 34747, 38603, 42863, 47623, 52903, 58771, 65293, 72547, 80603, 89533, 99469, 110503, 122777, 136417, 151573, 168409, 187111, 207877, 230969, 256609, 285121, 316801, 351991, 391073, 434521, 482789, 536423, 596021, 662231, 735809, 817561, 908381]

theorem smallC10_ok : smallC10.all E699Luc.primeB = true := by decide +kernel

theorem smallC10_prime : ∀ p ∈ smallC10, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 smallC10_ok p hp)

def lucC10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1008421, 10, 2, 1, 1, 5), (1120001, 3, 8, 0, 4, 1), (1190701, 11, 2, 5, 2, 2), (1323001, 34, 3, 3, 3, 2), (1451521, 13, 9, 4, 1, 1), (1543501, 13, 2, 2, 3, 3), (1693441, 17, 8, 3, 1, 2), (1881601, 11, 9, 1, 2, 2), (2073601, 7, 10, 4, 2, 0), (2296351, 6, 1, 8, 2, 1), (2551501, 11, 2, 6, 3, 1), (2800001, 3, 7, 0, 5, 1), (3072001, 37, 13, 1, 3, 0), (3333961, 17, 3, 5, 1, 3), (3686401, 14, 14, 2, 2, 0), (4082401, 53, 5, 6, 2, 1), (4480001, 3, 10, 0, 4, 1), (4960117, 6, 2, 11, 0, 1), (5488001, 3, 7, 0, 3, 3), (5904901, 2, 2, 10, 2, 0), (6561001, 11, 3, 8, 3, 0), (7290001, 14, 4, 6, 4, 0), (7779241, 11, 3, 4, 1, 4), (8640001, 11, 9, 3, 4, 0), (9375001, 7, 3, 1, 8, 0), (10125001, 7, 3, 4, 6, 0), (11200001, 3, 9, 0, 5, 1), (12441601, 11, 11, 5, 2, 0), (13778101, 18, 2, 9, 2, 1), (15240961, 11, 8, 5, 1, 2), (16796161, 13, 9, 8, 1, 0), (18144001, 13, 8, 4, 3, 1), (20160001, 34, 9, 2, 4, 1), (22127617, 5, 10, 2, 0, 4), (24576001, 11, 16, 1, 3, 0), (27227341, 2, 2, 4, 1, 5), (30105601, 17, 13, 1, 2, 2), (33177601, 26, 14, 4, 2, 0), (35389441, 7, 18, 3, 1, 0), (39191041, 11, 9, 7, 1, 1), (41990401, 11, 8, 8, 2, 0), (45722881, 11, 8, 6, 1, 2), (50803201, 17, 9, 4, 2, 2), (56448001, 23, 10, 2, 3, 2), (62500001, 6, 5, 0, 9, 0), (66679201, 22, 5, 5, 2, 3), (73811251, 2, 1, 10, 4, 0), (82012501, 14, 2, 8, 5, 0), (90037501, 2, 2, 1, 5, 4), (100018801, 19, 4, 6, 2, 3), (111132001, 13, 5, 4, 3, 3), (122472001, 13, 6, 7, 3, 1), (135475201, 31, 12, 3, 2, 2), (150028201, 13, 3, 7, 2, 3), (162000001, 23, 7, 4, 6, 0), (179159041, 7, 14, 7, 1, 0), (196875001, 19, 3, 2, 8, 1), (217728001, 11, 10, 5, 3, 1), (240100001, 3, 5, 0, 5, 4), (265781251, 2, 1, 5, 7, 1), (294122501, 2, 2, 0, 4, 6), (322694401, 17, 8, 1, 2, 5), (355622401, 22, 9, 4, 2, 3), (393750001, 11, 4, 2, 8, 1), (432000001, 14, 10, 3, 6, 0), (478296901, 2, 2, 14, 2, 0), (529420501, 10, 2, 2, 3, 6), (588000001, 17, 8, 1, 6, 2), (653184001, 11, 10, 6, 3, 1), (725760001, 11, 11, 4, 4, 1), (800483797, 2, 2, 5, 0, 7), (889426441, 22, 3, 3, 1, 7), (984375001, 34, 3, 2, 9, 1), (1093705579, 7, 1, 13, 0, 3), (1210104001, 13, 6, 2, 3, 5), (1344252673, 5, 8, 7, 0, 4), (1492992001, 11, 14, 6, 3, 0), (1652195329, 26, 15, 1, 0, 5), (1835008001, 6, 21, 0, 3, 1), (2016000001, 23, 11, 2, 6, 1), (2239488001, 17, 13, 7, 3, 0), (2477260801, 17, 19, 3, 2, 1), (2717908993, 5, 25, 4, 0, 0), (3010560001, 26, 15, 1, 4, 2), (3333197953, 10, 7, 12, 0, 2), (3687936001, 19, 12, 1, 3, 4), (4082400001, 37, 8, 6, 5, 1), (4517721601, 11, 9, 1, 2, 6), (4941258001, 17, 4, 1, 3, 7), (5486745601, 22, 11, 7, 2, 2), (6000000001, 19, 10, 1, 9, 0), (6644531251, 3, 1, 5, 9, 1), (7318708993, 5, 8, 5, 0, 6), (8128512001, 19, 14, 4, 3, 2), (9000000001, 13, 9, 2, 9, 0), (9924365431, 12, 1, 10, 1, 5), (10886400001, 17, 11, 5, 5, 1), (12055837501, 2, 2, 9, 5, 2), (13276569601, 19, 13, 3, 2, 4), (14702763601, 43, 4, 7, 2, 5), (15946875001, 13, 3, 6, 8, 1), (17718750001, 22, 4, 4, 9, 1)]

set_option maxRecDepth 100000 in
theorem lucC10_ok : lucC10.all (fun t => E699Luc.lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

theorem lucC10_prime : ∀ p ∈ lucC10.map (·.1), p.Prime := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact E699Luc.lucOK_sound (List.all_eq_true.1 lucC10_ok t ht)

def chain10 : List ℕ := smallC10 ++ lucC10.map (·.1)

theorem chain10_prime : ∀ p ∈ chain10, p.Prime := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact smallC10_prime p h
  · exact lucC10_prime p h

set_option maxRecDepth 100000 in
theorem chain10_chain : chainR 10 9 8000 chain10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chain10_last : 17718750001 ∈ chain10 := by decide +kernel

theorem nagura10_mid (N : ℕ) (h1 : 8000 ≤ N) (h2 : N < 17179869184) :
    ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N :=
  chainR_cover 10 9 chain10 8000 chain10_prime chain10_chain N h1 ⟨_, chain10_last, by omega⟩

theorem nagura10_large (hL : LB ((950833 : ℝ) / 1000000) 339) (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 17179869184 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N := by
  by_contra hcon
  push Not at hcon
  set M := 10 * N / 9 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hLM := hL M
  have hUN := hU N
  have hN0 : (17179869184 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (131072 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (10 * N - 8 : ℝ) / 9 ≤ M := by
    have : 10 * N ≤ 9 * M + 8 := by omega
    have : (10 : ℝ) * N ≤ 9 * M + 8 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 10 / 9 * N := by
    have : 9 * M ≤ 10 * N := by omega
    have : (9 : ℝ) * M ≤ 10 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((10541 : ℝ) / 10000) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 131072 = 17 * Real.log 2 := by
    rw [show (131072 : ℝ) = 2 ^ 17 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 131072 + (s / 131072 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 131072 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 23 + s / 65536 := by
    linarith [log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((10541 : ℝ) / 10000) * s) * (23 + s / 65536) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S N ≤ (65269 : ℝ) / 62500 * s ^ 2 + 539 * s := by rw [← hsN]; exact hUN
  have hSM : (950833 : ℝ) / 1000000 * M - 339 * ((10541 : ℝ) / 10000 * s) ≤ S M := by
    nlinarith
  have hkey : S M ≤ S N + 2 * ((((10541 : ℝ) / 10000) * s) * (23 + s / 65536)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (10 * s ^ 2 - 8 : ℝ) / 9 ≤ M := by rw [← hsN]; exact hMge
  have hss : 131072 * s ≤ s * s := by nlinarith
  nlinarith

theorem nagura10 (hL : LB ((950833 : ℝ) / 1000000) 339) (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 8000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N := by
  by_cases h : N < 17179869184
  · exact nagura10_mid N hN h
  · exact nagura10_large hL hU N (by omega)

end E699N3
end
