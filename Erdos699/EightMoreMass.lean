module

public import Erdos699.EightPeakTotal
public import Erdos699.Eight025Height
public import Erdos699.EightThreeForms
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The product of the four small prime powers in a tall row

Use the full levels, before removing any common divisors. Passing from
eight to nine offsets can only increase each peak. Rounding the four
levels up costs at most four units on the millionth-power scale.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PeakBoundary
open Slots Nine Finset ShortSpan CyclicEight

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2000000

variable {n j : ℕ}

theorem triple_large (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 2^500000000 ≤ n := by
  apply high_height hij hj hbad
  rcases hr with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem tall_mass (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hn : 2^500000000 ≤ n) : mass n 8 ^ 1000000 ≤ n^2885153 := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7)
  have hn1 : 1 < n := by clear * - hij hj; omega
  have hs := upper_sum (full_valid hin hn) (levels_max (by clear * - hij hj; omega))
  let U := fun p => low 9 1000000 n p + 1
  have hsum : ∑ p ∈ indices 8, U p ≤ 2885153 := by
    clear * - hs U
    rw [show indices 8 = {2,3,5,7} by decide +kernel]
    simp [U]
    simp only [Quad.sum, levels, Quad.pack] at hs
    omega
  apply le_trans _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1) hsum)
  rw [mass, ← prod_pow, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro p hp
  have hcomp : top n 8 p ≤ top n 9 p :=
    Nat.pow_le_pow_right (mem_filter.mp hp).2.pos (Finset.sup_le fun s hs =>
      le_sup (f:=fun t => (n-t).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
  apply (Nat.pow_le_pow_left hcomp _).trans
  apply (Nat.le_pow_clog hn1 _).trans
  apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1)
  change levelAt 9 1000000 n p ≤ levelAt 9 1000000 n p - 1 + 1
  clear * - n p
  omega

end Erdos699.Peaks.Eight.PeakBoundary
