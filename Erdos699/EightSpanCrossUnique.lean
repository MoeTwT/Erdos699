module

public import Erdos699.EightSpanCrossLow
public import Erdos699.EightSplitCrossMiddle
public import Erdos699.EightSpanCrossUpper
public import Erdos699.EightSpanCrossBounds
public import Erdos699.EightThreeClasses
import all Erdos699.EightOrdTwo

/-!
# Joint uniqueness across five placements

For two rows in different families, the small-span estimate forces
the lower endpoint of the middle range. The unbounded large-span
estimate forces its upper endpoint. Thus one of the middle certificates
applies, with no assumption on the order of the two families.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Slots

set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1000000000

theorem no_cross_increase {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hc : Cross (residues n 3) (residues m 3)) (hlt : n < m) : False := by
  have hx := cross_profile_of_failure hij hj hbad (by
    rcases hc with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1)
  have hy := cross_profile_of_failure hik hk hbad' (by
    rcases hc with h|h
    · exact Or.inr h.2
    · exact Or.inl h.2)
  have hn : 1 < n := by omega
  refine exclude_block hij hj hbad hik hk hbad' hx hy (cross_middle hc ?_ ?_)
  · exact Nat.le_log_of_pow_le hn (cross_growth hij hj hbad hik hk hbad' hc hx hy hlt)
  · have hm := cross_upper hij hj hbad hik hk hbad' hc hx hy
    have hup : m^1000 < n^10000 := by
      rw [show 10000 = 10 * 1000 by decide, pow_mul]
      exact Nat.pow_lt_pow_left hm (by decide)
    exact (Nat.log_lt_of_lt_pow (pow_ne_zero _ (by omega : m ≠ 0)) hup).le

theorem cross_unique {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hc : Cross (residues n 3) (residues m 3)) : n = m := by
  have hc' : Cross (residues m 3) (residues n 3) := by
    rcases hc with h|h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  exact le_antisymm
    (le_of_not_gt (no_cross_increase hik hk hbad' hij hj hbad hc'))
    (le_of_not_gt (no_cross_increase hij hj hbad hik hk hbad' hc))

end Erdos699.Peaks.Eight.ShortSpan.Three

namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight.ShortSpan.Three

theorem five_unique {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (ha : InPair (n%9261000) ∨ InTriple (n%9261000))
    (hb : InPair (m%9261000) ∨ InTriple (m%9261000)) : n = m := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact orders_unique hij hj hbad hik hk hbad' (in_pair ha) (in_pair hb)
  · exact cross_unique hij hj hbad hik hk hbad' (.inl ⟨in_pair ha, triple_placement hb⟩)
  · exact cross_unique hij hj hbad hik hk hbad' (.inr ⟨triple_placement ha, in_pair hb⟩)
  · exact Erdos699.Peaks.Eight.ShortSpan.Three.unique hij hj hbad hik hk hbad'
      (triple_placement ha) (triple_placement hb)

end Erdos699.CyclicEight
