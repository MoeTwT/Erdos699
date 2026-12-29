module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Modular certificates for integral linear systems

A matrix with trivial kernel modulo p has trivial integral kernel for any
integer modulus p > 1. The argument divides a putative kernel vector by p
and descends on the absolute value of a single chosen coordinate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Modular025
open Finset

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {ι ρ : Type*} [Fintype ι] {p : ℕ} {A : ρ → ι → ℤ}

/-- The matrix has trivial kernel modulo p. The rows may be indexed by
any type. Only the set of columns needs to be finite. -/
def Full (p : ℕ) (A : ρ → ι → ℤ) : Prop :=
  ∀ x : ι → ℤ, (∀ r, (p:ℤ) ∣ ∑ i, x i * A r i) → ∀ i, (p:ℤ) ∣ x i

/-- Infinite descent works for composite moduli as well. -/
theorem zero_of_full (hp : 1 < p) (hA : Full p A) {x : ι → ℤ}
    (hx : ∀ r, ∑ i, x i * A r i = 0) (i : ι) : x i = 0 := by
  generalize hm : (x i).natAbs = m
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    have hd := hA x (fun r => by rw [hx]; exact dvd_zero _)
    let y (j : ι) := Classical.choose (hd j)
    have hy (j : ι) : x j = (p:ℤ)*y j := Classical.choose_spec (hd j)
    have hy0 (r : ρ) : ∑ j, y j * A r j = 0 := by
      have he : (p:ℤ)*(∑ j, y j * A r j) = 0 := by
        rw [mul_sum]
        simpa only [hy,mul_assoc] using hx r
      exact (mul_eq_zero.mp he).resolve_left (by omega)
    by_cases hi : y i = 0
    · rw [hy i,hi,mul_zero]
    have hlt : (y i).natAbs < m := by
      rw [← hm,hy i,Int.natAbs_mul,Int.natAbs_natCast]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp (Int.natAbs_pos.mpr hi)
    exact (hi (ih _ hlt hy0 rfl)).elim

end Erdos699.Peaks.Eight.Modular025
