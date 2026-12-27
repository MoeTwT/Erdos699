module

public import Erdos699.EightUniformCover
public import Erdos699.EightOrd1340

/-!
# The 73 classes remaining after exclusion of the order 1340
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

def rowClasses73 := rowClasses74.filter fun a => decide (a ≠ 927129)
def placements73 := positionsOf rowClasses73

theorem rowClasses73_check :
    rowClasses73.length = 73 ∧ rowClasses73.Nodup ∧ 927129 ∉ rowClasses73 ∧
    (∀ a ∈ rowClasses73, a < 9261000) ∧ ⟨1,3,4,0⟩ ∉ placements73 := by
  decide +kernel

theorem placements73_length : placements73.length = 73 := by
  rw [placements73, positionsOf, List.length_map, rowClasses73_check.1]

theorem cover73 : RowCover rowClasses73 := by
  apply cover74_uniform.remove 927129
  intro n j hij hj he
  exact order1340 hij hj (he.trans (by decide))

theorem outside_row_classes73_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses73) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact cover73.outside hi hij hj hc

theorem rows_in_block73_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 73 := by
  exact (cover73.in_block hk hk' hbox hbad).trans_eq rowClasses73_check.1

theorem scaled_count73_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 73 := by
  simpa only [rowClasses73_check.1] using cover73.scaled t hbad

end Erdos699.CyclicEight
