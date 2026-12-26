module

public import Erdos699.NineBranchCover

/-!
# The remaining locations in column nine

The choice of a maximizing position need not be unique. Every such
choice gives a member of the same explicitly checked list.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Nine Peaks.Slots

def NineLocations (n : ℕ) : Prop :=
  ∀ pos : ℕ → ℕ, (∀ p, pos p < 9) → (∀ p, top n 9 p ∣ n-pos p) →
    Quad.pack pos ∈ Portfolio.remaining24

theorem nine_locations {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    NineLocations n := by
  intro pos ht hd
  exact Portfolio.mem_remaining24 hij hj ht hd hbad (nine_restrictions hij hj hbad)

/-- In particular, the final four positions are unavailable, and
the only two primes that can occupy the same position are 2 and 5. -/
theorem nine_location_bounds {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    pos 2 < 5 ∧ pos 3 < 4 ∧ pos 5 < 5 ∧ pos 7 < 4 ∧
      pos 2 ≠ pos 3 ∧ pos 2 ≠ pos 7 ∧ pos 3 ≠ pos 5 ∧
      pos 3 ≠ pos 7 ∧ pos 5 ≠ pos 7 :=
  Portfolio.remaining28_bounds (Portfolio.remaining24_subset (h pos ht hd))

/-- The last possible slot determines both positions at 3 and 7. -/
theorem nine_location_last {n : ℕ} (h : NineLocations n) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (h4 : pos 2 = 4 ∨ pos 5 = 4) :
    Quad.pack pos = ⟨2,0,4,1⟩ ∨ Quad.pack pos = ⟨4,0,2,1⟩ :=
  Portfolio.remaining28_last (Portfolio.remaining24_subset (h pos ht hd)) h4

end Erdos699
