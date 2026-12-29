module

public import Erdos699.EightJetProjected

/-! # Reflection of an interpolation inequality across the triangular grid -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open JetCover.LineReduction TwentyThree

set_option Elab.async false
set_option exponentiation.threshold 2000000000

def mirrored (S : Sites) : Sites := S.map fun u => (u.1,u.1-u.2.1,u.2.2)

theorem mirrored_sum {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (S : Sites)
    (hg : ∀ u ∈ S, u.2.1 ≤ u.1 ∧ u.1 ≤ 7) :
    ((mirrored S).map fun u => u.2.2 * score n j (u.1,u.2.1)).sum =
      (S.map fun u => u.2.2 * score n (n-j) (u.1,u.2.1)).sum := by
  rw [mirrored,List.map_map]
  refine congrArg (fun l : List ℕ => l.sum) ?_
  apply List.map_congr_left
  rintro ⟨t,s,b⟩ h
  have ht : s ≤ t ∧ t ≤ 7 := hg _ h
  change b * Nat.log n (Nat.gcd (n-t) (j-(t-s)) ^ 1000000) =
    b * Nat.log n (Nat.gcd (n-t) (n-j-s) ^ 1000000)
  refine congrArg (fun g : ℕ => b * Nat.log n (g ^ 1000000)) ?_
  rw [show j-(t-s) = n-t-(n-j-s) by omega, Nat.gcd_self_sub_right (by omega)]

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
