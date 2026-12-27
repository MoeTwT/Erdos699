module

public import Erdos699.EightReduction
public import Erdos699.EightRowClasses
public import Erdos699.EightHighDigits
public import Erdos699.Reduction

/-!
# Uniform consequences for all columns from seven onwards

The seventh column and all columns from nine onwards are unconditional.
Consequently, every failure in this range is at eight. The bound counts
distinct rows, allowing the other index to vary with the row.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Nine Peaks.Eight Peaks.Slots

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000

theorem failure_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    i = 8 := by
  by_cases h : i = 7
  · subst i
    exact (hbad (Seven.column_seven hij hj)).elim
  by_contra he
  exact hbad (columns_ge_nine (by omega) hij hj)

/-- A single congruence test suffices for every column from seven onwards. -/
theorem outside_row_classes_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  exact hc (class_of_failure hij hj hbad)

/-- An unconditional region around every rational slope of sufficiently small denominator. -/
theorem rational_strip_ge_seven {n i j a b : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2) (hb : 0 < b) (ha : a ≤ b)
    (hden : b^1000000 ≤ n^133980)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact h (rational_strip_sharp hij hj hb ha hden hdis)

/-- A complementary region that trades the denominator against the approximation error. -/
theorem twisted_strip_ge_seven {n i j a b : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2) (hb : 0 < b) (ha : a ≤ b)
    (hden : (b^2 * max b (Nat.dist (b*j) (a*n)))^1000000 ≤ n^690630)
    (hdis : Nat.dist (b*j) (a*n) ^ 1000000 ≤ n^633980) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact h (rational_strip_twist hij hj hb ha hden hdis)

private theorem endpoint_denom {n b : ℕ} (hb : 0 < b) (hn : b^100000000 ≤ n) :
    b^1000000 ≤ n^133980 :=
  ((Nat.pow_le_pow_right hb (by decide : 1000000 ≤ 100000000)).trans hn).trans
    (Nat.le_self_pow (by decide : 133980 ≠ 0) n)

/-- The two endpoints correspond to slopes zero and one half. -/
theorem endpoint_gap_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    n^633980 < (min j (n-2*j))^1000000 := by
  obtain rfl := failure_ge_seven hi hij hj hbad
  have two := endpoint_denom (b:=2) (by decide) (large hij hj hbad)
  apply Nat.lt_of_not_ge
  intro h
  apply hbad
  rcases le_total j (n-2*j) with hl|hr
  · rw [min_eq_left hl] at h
    refine rational_strip_sharp (b:=1) (a:=0) hij hj (by decide) (by decide)
      ((Nat.pow_le_pow_left (by decide : 1 ≤ 2) _).trans two) ?_
    rwa [one_mul, zero_mul, Nat.dist_eq_max_sub_min, max_eq_left (Nat.zero_le _),
      min_eq_right (Nat.zero_le _), Nat.sub_zero]
  · rw [min_eq_right hr] at h
    refine rational_strip_sharp (b:=2) (a:=1) hij hj (by decide) (by decide) two ?_
    have hle : 2*j ≤ n := (Nat.mul_comm 2 j).le.trans ((Nat.le_div_iff_mul_le (by decide)).mp hj)
    rwa [one_mul, Nat.dist_eq_max_sub_min, max_eq_right hle, min_eq_left hle]

theorem exceptional_count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 1701 + 7 * ((concentrated.length - 1) * 810) := by
  have h8 (n : ℕ) (hn : n ∈ s) : ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨j,hij,hj,h⟩
  exact absolute_count h8

theorem eventually_ge_seven :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i j : ℕ, 7 ≤ i → i < j → j ≤ n/2 →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨N,hN⟩ := eight_eventually
  refine ⟨N,fun n hn i j hi hij hj => ?_⟩
  by_contra h
  obtain rfl := failure_ge_seven hi hij hj h
  exact h (hN n hn j hij hj)

end Erdos699
