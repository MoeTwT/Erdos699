module

public import Erdos699.CubicFew
public import Erdos699.CubicSixCount
public import Erdos699.CubicMinorCount
public import Erdos699.Small
public import Erdos699.Spacing
public import Erdos699.Target

/-!
# The original conclusion holds on a set of rows of density one

We count a row once if any admissible pair of columns fails, without
limiting either column. The bound does not imply that every row works.
-/

@[expose] public section
namespace Erdos699
open Finset Erdos699I3

/-- The original statement on a single row. -/
def Row (n : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem all_rows : Statement ↔ ∀ n, Row n := Iff.rfl

private theorem split_row {n : ℕ} (h : ¬ Row n) (hc : ¬ CubicBad n) : HigherBad n := by
  by_contra hb
  apply h
  intro i j hi hij hj
  by_cases hi2 : i ≤ 2
  · exact of_le_two hi hij hj hi2
  by_contra he
  by_cases hi3 : i = 3
  · subst i
    exact hc ⟨j, hij, hj, he⟩
  exact hb ⟨i, j, by omega, hij, hj, he⟩

set_option exponentiation.threshold 2048 in
private theorem absorb {k : ℕ} (hk : 1025 ≤ k) :
    2 ^ 1024 + k * (16 * recordCount) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have h : 16 * recordCount ≤ 2 ^ 1024 := by decide +kernel
    rw [Nat.succ_mul, pow_succ]
    omega

/-- A fifth-root bound simultaneous in all columns. -/
theorem dyadic_count {k : ℕ} (hk : 1025 ≤ k) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (5 * k) ∧ ¬ Row n) : S.card + 8 ≤ 10 * 2 ^ k := by
  classical
  have hc := Counting.cubic_count k (S.filter CubicBad) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    exact ⟨(hs n h).1, h'⟩)
  have hh := higher_count k (S.filter fun n => ¬ CubicBad n) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    have := Nat.lt_two_pow_self (n := k)
    exact ⟨(hs n h).1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      split_row (hs n h).2 h'⟩)
  have heq := card_filter_add_card_filter_not (s := S) CubicBad
  have := absorb hk
  omega

/-- For arbitrary N ≥ 2^5125, at most 20·N^(1/5) rows up to N can fail.
The conclusion is expressed wholly in natural numbers. -/
theorem exceptional_count {N : ℕ} (hN : 2 ^ 5125 ≤ N) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ N ∧ ¬ Row n) : S.card ^ 5 ≤ 20 ^ 5 * N := by
  let k := Nat.log 2 N / 5
  have hk : 1025 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
    unfold k
    omega
  have hu : N ≤ 2 ^ (5 * (k + 1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    omega
  have hd := dyadic_count (show 1025 ≤ k + 1 by omega) S fun n hn =>
    ⟨(hs n hn).1.trans hu, (hs n hn).2⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 2 ^ (k * 5) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (Nat.log 2 N) 5)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  rw [pow_succ] at hd
  refine (Nat.pow_le_pow_left (show S.card ≤ 20 * 2 ^ k by omega) 5).trans ?_
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ hl

/-- Combining the fourth divided difference with the uniform estimate
for indices above three. -/
theorem dyadic_count_improved {k : ℕ} (hk : 147 ≤ k) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (36 * k) ∧ ¬ Row n) :
    S.card + 1170 ≤ 1172 * 2 ^ (7 * k) := by
  classical
  have hc := Counting.cubic_count_improved k (S.filter CubicBad) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    exact ⟨(hs n h).1, h'⟩)
  have hh := higher_count (7 * k) (S.filter fun n => ¬ CubicBad n) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    have := Nat.lt_two_pow_self (n := 7*k)
    exact ⟨(hs n h).1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      split_row (hs n h).2 h'⟩)
  have heq := card_filter_add_card_filter_not (s := S) CubicBad
  have := absorb (by omega : 1025 ≤ 7*k)
  omega

/-- An explicit all-index row count with exponent 7/36 < 1/5.
The older fifth-root bound has a smaller leading constant. -/
theorem exceptional_count_improved {N : ℕ} (hN : 2 ^ 5256 ≤ N) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ N ∧ ¬ Row n) : S.card ^ 36 ≤ 150016 ^ 36 * N ^ 7 := by
  let k := Nat.log 2 N / 36
  have hk : 146 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
    unfold k
    omega
  have hu : N ≤ 2 ^ (36 * (k + 1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    omega
  have hd := dyadic_count_improved (show 147 ≤ k + 1 by omega) S fun n hn =>
    ⟨(hs n hn).1.trans hu, (hs n hn).2⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 2 ^ (k * 36) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (Nat.log 2 N) 36)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  rw [Nat.mul_succ, pow_add] at hd
  refine (Nat.pow_le_pow_left (show S.card ≤ 150016 * 2 ^ (7*k) by omega) 36).trans ?_
  rw [mul_pow, ← pow_mul, show 7 * k * 36 = k * 36 * 7 by ring, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 7)

/-- Combining the fourth and fifth divided differences with the uniform estimate
for indices above three. -/
theorem dyadic_count_six {k : ℕ} (hk : 94 ≤ k) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (57 * k) ∧ ¬ Row n) :
    S.card + 7740 ≤ 7742 * 2 ^ (11 * k) := by
  classical
  have hc := Counting.cubic_count_six k (S.filter CubicBad) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    exact ⟨(hs n h).1, h'⟩)
  have hh := higher_count (11 * k) (S.filter fun n => ¬ CubicBad n) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    have := Nat.lt_two_pow_self (n := 11*k)
    exact ⟨(hs n h).1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      split_row (hs n h).2 h'⟩)
  have heq := card_filter_add_card_filter_not (s := S) CubicBad
  have := absorb (by omega : 1025 ≤ 11*k)
  omega

/-- An explicit all-index row count with exponent 11/57 < 7/36.
The older fifth-root bound has a smaller leading constant. -/
theorem exceptional_count_six {N : ℕ} (hN : 2 ^ 5301 ≤ N) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ N ∧ ¬ Row n) : S.card ^ 57 ≤ 15855616 ^ 57 * N ^ 11 := by
  let k := Nat.log 2 N / 57
  have hk : 93 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
    unfold k
    omega
  have hu : N ≤ 2 ^ (57 * (k + 1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    omega
  have hd := dyadic_count_six (show 94 ≤ k + 1 by omega) S fun n hn =>
    ⟨(hs n hn).1.trans hu, (hs n hn).2⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 2 ^ (k * 57) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (Nat.log 2 N) 57)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  rw [Nat.mul_succ, pow_add] at hd
  refine (Nat.pow_le_pow_left (show S.card ≤ 15855616 * 2 ^ (11*k) by omega) 57).trans ?_
  rw [mul_pow, ← pow_mul, show 11 * k * 57 = k * 57 * 11 by ring, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 11)

theorem dyadic_count_minor {k : ℕ} (hk : 205 ≤ k) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ 2 ^ (26 * k) ∧ ¬ Row n) :
    S.card + 46000 ≤ 46002 * 2 ^ (5 * k) := by
  classical
  have hc := Counting.cubic_count_minor k (S.filter CubicBad) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    exact ⟨(hs n h).1, h'⟩)
  have hh := higher_count (5 * k) (S.filter fun n => ¬ CubicBad n) (by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    have := Nat.lt_two_pow_self (n := 5*k)
    exact ⟨(hs n h).1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      split_row (hs n h).2 h'⟩)
  have heq := card_filter_add_card_filter_not (s := S) CubicBad
  have := absorb (by omega : 1025 ≤ 5*k)
  omega

/-- An explicit all-index row count with exponent 5/26 < 11/57.
The six-point determinant combines three fifth divided differences. -/
theorem exceptional_count_minor {N : ℕ} (hN : 2 ^ 5304 ≤ N) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n ≤ N ∧ ¬ Row n) : S.card ^ 26 ≤ 1472064 ^ 26 * N ^ 5 := by
  let k := Nat.log 2 N / 26
  have hk : 204 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
    unfold k
    omega
  have hu : N ≤ 2 ^ (26 * (k + 1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    omega
  have hd := dyadic_count_minor (show 205 ≤ k + 1 by omega) S fun n hn =>
    ⟨(hs n hn).1.trans hu, (hs n hn).2⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 2 ^ (k * 26) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (Nat.log 2 N) 26)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  rw [Nat.mul_succ, pow_add] at hd
  refine (Nat.pow_le_pow_left (show S.card ≤ 1472064 * 2 ^ (5*k) by omega) 26).trans ?_
  rw [mul_pow, ← pow_mul, show 5 * k * 26 = k * 26 * 5 by ring, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 5)

/-- In the usual epsilon definition of density, it suffices to test 1/d
for positive integer d. This form works for d = 0 as well. -/
theorem density_one (d : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ, (∀ n ∈ S, n ≤ N ∧ ¬ Row n) →
      d * S.card < N := by
  refine ⟨max (2 ^ 5125) ((20 * d) ^ 5 + 1), ?_⟩
  intro N hN S hs
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hN
  have hpos : 0 < N := by omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    (d * S.card) ^ 5 ≤ d ^ 5 * (20 ^ 5 * N) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (exceptional_count h₁ S hs)
    _ = (20 * d) ^ 5 * N := by ring
    _ < N ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right h₂ hpos
    _ ≤ N ^ 5 := Nat.pow_le_pow_right hpos (by decide)

end Erdos699
