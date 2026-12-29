module

public import Erdos699.Eight025EqualMarks

/-! # A larger local bound at the single marks of the occupied rows -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 250000

theorem occupied_large145 {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (h17 : markCount n j ≤ 17)
    (ht : t ∈ ({0,1,2,5} : Finset ℕ)) (hs : s ∈ marks n j t) :
    2^145 < Nat.gcd (n-t) (j-s) := by
  have he := h17.antisymm (seventeen_marks hij hj hbad hr)
  have hc := (equality_shape hij hj hbad hr he).1 t ht
  have ht8 : t < 8 := by clear * - ht; simp at ht; omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 145 ≤ 12299900)).trans_lt
    (single_mark_huge hij hj hbad hr ht8 hc.le hs)

end Erdos699.Peaks.Eight.Quartic025
