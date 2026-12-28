module

public import Erdos699.EightOrders69
public import Erdos699.EightTable68
public import Erdos699.EightNarrowRows
public import Erdos699.EightOrd0162

/-!
# The 68 surviving residue classes after excluding the order 0162
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem cover68 : RowCover rowClasses68 := by
  apply cover69.remove 2256256
  intro n j hij hj he
  exact order0162 hij hj (he.trans (by decide))

theorem outside_row_classes68_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses68) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact cover68.outside hi hij hj hc

theorem short0162_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (h : n % 25 = 6 ∨ n % 45 = 1) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  outside_row_classes68_ge_seven hi hij hj (outside_short0162 h)

theorem rows_in_block68_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 68 := by
  exact (cover68.in_block hk hk' hbox hbad).trans_eq rowClasses68_check.1

theorem scaled_count68_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 68 := by
  simpa only [rowClasses68_check.1] using cover68.scaled t hbad

theorem no_cube_rows68_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hmiss : ∀ n ∈ s, ¬8 ∣ n-2 ∧ ¬27 ∣ n-2 ∧ ¬125 ∣ n-2 ∧ ¬343 ∣ n-2)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 4 := by
  have ht := cover68.no_cube_rows hk hk' hbox hmiss hbad
  rw [away_two68] at ht
  exact ht

theorem five_slot68_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (h : 6 ≤ n % 125) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  outside_row_classes68_ge_seven hi hij hj (outside_five_slot68 h)

end Erdos699.CyclicEight
