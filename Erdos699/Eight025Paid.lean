module

public import Erdos699.Eight025ConicRows

/-!
# Rows supported on two labels up to a bounded multiplier
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset ShortSpan
set_option exponentiation.threshold 2000

def Paid (n j t : ℕ) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ t ∧ ∀ Z : ℕ, Nat.gcd (n-t) (j-a) ∣ Z →
    Nat.gcd (n-t) (j-b) ∣ Z → ∃ C : ℕ, 0 < C ∧ C ≤ 2^950 ∧ n-t ∣ C*Z

theorem paid_of_two {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t ∈ ({3,4,6,7} : Finset ℕ))
    (hc : (largeRow n t).card ≤ 2) : Paid n j t := by
  obtain ⟨a,b,hab,hb,_,_,hpay⟩ := two_labels hij hj hbad (by simp at ht; omega) (free hr ht) hc
  exact ⟨a,b,hab,hb,fun Z ha hb ↦ ⟨420, by decide, by decide, hpay Z ha hb⟩⟩

end Erdos699.Peaks.Eight.Conic025
