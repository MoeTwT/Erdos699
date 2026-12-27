module

public import Erdos699.EightOrders72
public import Erdos699.EightTable71
public import Erdos699.EightNarrowRows
public import Erdos699.EightOrd0341

/-!
# The 71 surviving residue classes after excluding the order 0341
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem cover71 : RowCover rowClasses71 := by
  apply cover72.remove 2442504
  intro n j hij hj he
  exact order0341 hij hj (he.trans (by decide))

theorem outside_row_classes71_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses71) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact cover71.outside hi hij hj hc

theorem rows_in_block71_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 71 := by
  exact (cover71.in_block hk hk' hbox hbad).trans_eq rowClasses71_check.1

theorem scaled_count71_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 71 := by
  simpa only [rowClasses71_check.1] using cover71.scaled t hbad

theorem no_cube_rows71_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hmiss : ∀ n ∈ s, ¬8 ∣ n-2 ∧ ¬27 ∣ n-2 ∧ ¬125 ∣ n-2 ∧ ¬343 ∣ n-2)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 6 := by
  have ht := cover71.no_cube_rows hk hk' hbox hmiss hbad
  rw [away_two71] at ht
  exact ht

end Erdos699.CyclicEight
