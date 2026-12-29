module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Range

/-!
# One multiplier for every small grid divisor

Keep the same multiplier in all rows. A common multiple in a row
divisibility test only needs to contain this multiplier once.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset
set_option Elab.async false
set_option exponentiation.threshold 1000000000

def loss (n j : ℕ) := ∏ t ∈ range 8, ∏ s ∈ range 8, min (Nat.gcd (n-t) (j-s)) (2^145)

theorem loss_pos {n j : ℕ} (hn : 8 ≤ n) : 0 < loss n j := by
  apply prod_pos
  intro t ht
  have := mem_range.mp ht
  exact prod_pos fun s _ => lt_min (Nat.gcd_pos_of_pos_left _ (by omega)) (by decide)

theorem loss_le (n j : ℕ) : loss n j ≤ 2^9280 := by
  calc
    _ ≤ ∏ _t ∈ range 8, ∏ _s ∈ range 8, (2:ℕ)^145 :=
      prod_le_prod fun _ _ => prod_le_prod fun _ _ => min_le_right _ _
    _ = _ := by rw [prod_const,prod_const,card_range,← pow_mul,← pow_mul]

theorem small_dvd {n j t s : ℕ} (ht : t < 8) (hs : s ≤ t)
    (hg : Nat.gcd (n-t) (j-s) ≤ 2^145) : Nat.gcd (n-t) (j-s) ∣ loss n j := by
  let f := fun t s => min (Nat.gcd (n-t) (j-s)) (2^145)
  have he : Nat.gcd (n-t) (j-s) = f t s := (min_eq_left hg).symm
  rw [he]
  exact (dvd_prod_of_mem (f t) (mem_range.mpr (hs.trans_lt ht))).trans
    (dvd_prod_of_mem (fun t => ∏ s ∈ range 8, f t s) (mem_range.mpr ht))

private theorem transfer {a n g d e f b : ℕ} (ha : 1 < a) (hn : a^d ≤ n)
    (hg : n^e < g^f) (hf : f ≠ 0) (h : b*f ≤ d*e) : a^b < g := by
  apply (Nat.pow_lt_pow_iff_left hf).mp
  have h' := Nat.pow_le_pow_right (by omega : 0 < a) h
  rw [pow_mul,pow_mul] at h'
  exact (h'.trans (Nat.pow_le_pow_left hn e)).trans_lt hg

theorem huge {a n g : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hg : n^15374 < g^1000000) : a^12000 < g :=
  transfer ha hn hg (by decide) (by decide)

end Erdos699.Peaks.Eight.Solo
