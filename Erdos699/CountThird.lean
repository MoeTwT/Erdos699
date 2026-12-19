module

public import Mathlib

/-!
# Prime count for the triangular grid

For `k = ⌊2i/3⌋` and `m = 3k + 1 - i`, the desired strict inequality follows
from `3p + 2 ≤ i`. We count primes up to 58 at a few endpoints and use
the eight invertible classes modulo 30 for blocks of 25 further integers.
-/

@[expose] public section

namespace Erdos699

set_option maxRecDepth 2000 in
private theorem third_initial {x : ℕ} (hx : 34 ≤ x) (hu : x ≤ 58) :
    3 * x.primeCounting + 1 ≤ x ∧ (44 ≤ x → 3 * x.primeCounting + 2 ≤ x) := by
  by_cases h36 : x ≤ 36
  · have h := (Nat.monotone_primeCounting h36).trans_eq
      (show Nat.primeCounting 36 = 11 by decide +kernel)
    omega
  by_cases h40 : x ≤ 40
  · have h := (Nat.monotone_primeCounting h40).trans_eq
      (show Nat.primeCounting 40 = 12 by decide +kernel)
    omega
  by_cases h42 : x ≤ 42
  · have h := (Nat.monotone_primeCounting h42).trans_eq
      (show Nat.primeCounting 42 = 13 by decide +kernel)
    omega
  by_cases h46 : x ≤ 46
  · have h := (Nat.monotone_primeCounting h46).trans_eq
      (show Nat.primeCounting 46 = 14 by decide +kernel)
    omega
  by_cases h52 : x ≤ 52
  · have h := (Nat.monotone_primeCounting h52).trans_eq
      (show Nat.primeCounting 52 = 15 by decide +kernel)
    omega
  have h := (Nat.monotone_primeCounting hu).trans_eq
    (show Nat.primeCounting 58 = 16 by decide +kernel)
  omega

private theorem third_primes (x : ℕ) (hx : 34 ≤ x) :
    3 * x.primeCounting + 1 ≤ x ∧ (44 ≤ x → 3 * x.primeCounting + 2 ≤ x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hu : x ≤ 58
    · exact third_initial hx hu
    have hind := (ih (x - 25) (by omega) (by omega)).1
    have hg := Nat.primeCounting_add_le (a := 30) (k := x - 25)
      (by decide) (by omega) 25
    rw [Nat.sub_add_cancel (by omega : 25 ≤ x), show Nat.totient 30 = 8 by decide +kernel] at hg
    omega

/-- The remainder `t = 2i - 3k` costs at most six in the doubled degree estimate. -/
private theorem third_arithmetic (i p : ℕ) (h : 3 * p + 2 ≤ i) :
    3 * ((2 * i / 3) * (2 * i / 3 + 1) / 2) + (3 * (2 * i / 3) + 1 - i) * p <
      (3 * (2 * i / 3) + 1 - i) * i := by
  set k := 2 * i / 3
  set m := 3 * k + 1 - i
  let t := 2 * i - 3 * k
  have hm : m + i = 3 * k + 1 := by omega
  have ht : t + 3 * k = 2 * i := by dsimp [t]; omega
  have ht2 : t ≤ 2 := by omega
  have ht6 : t * (t + 1) ≤ 6 := Nat.mul_le_mul ht2 (show t + 1 ≤ 3 by omega)
  have he : (4 * i + 4) * m + t * (t + 1) = 9 * k * (k + 1) + 2 * i + 4 := by
    zify at hm ht ⊢
    linear_combination (4 * i + 4) * hm + (t + 2 * i - 3 * k + 1) * ht
  have hh : 2 * (k * (k + 1) / 2) ≤ k * (k + 1) := by omega
  linarith only [he, ht6, hh, Nat.mul_le_mul_left m h, show 2 ≤ i by omega]

/-- Count primes strictly below `i` for the common-prime threshold `p ≥ i`. -/
theorem third_count (i : ℕ) (hi : 35 ≤ i ∨ i = 29) :
    3 * ((2 * i / 3) * (2 * i / 3 + 1) / 2) + (3 * (2 * i / 3) + 1 - i) * (i - 1).primeCounting <
      (3 * (2 * i / 3) + 1 - i) * i := by
  apply third_arithmetic
  rcases hi with hi | rfl
  · have h := (third_primes (i - 1) (by omega)).1
    omega
  · change 3 * Nat.primeCounting 28 + 2 ≤ 29
    rw [show Nat.primeCounting 28 = 9 by decide +kernel]

/-- Count primes up to and including `i` for the strict threshold `p > i`. -/
theorem third_count_strict (i : ℕ) (hi : 44 ≤ i) :
    3 * ((2 * i / 3) * (2 * i / 3 + 1) / 2) + (3 * (2 * i / 3) + 1 - i) * i.primeCounting <
      (3 * (2 * i / 3) + 1 - i) * i :=
  third_arithmetic i i.primeCounting ((third_primes i (by omega)).2 hi)

end Erdos699
