module

public import Erdos699.EightOrders70
public import Erdos699.EightTable69
public import Erdos699.EightNarrowRows
public import Erdos699.EightNext25Finish

/-!
# The 69 surviving residue classes after excluding the order 0413
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem cover69 : RowCover rowClasses69 := by
  apply cover70.remove 5217376
  intro n j hij hj he
  exact order0413 hij hj (he.trans (by decide))

theorem outside_row_classes69_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses69) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact cover69.outside hi hij hj hc

theorem short31_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (h : n % 63 = 31 ∨ n % 105 = 31) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  outside_row_classes69_ge_seven hi hij hj (outside_short31 h)

theorem rows_in_block69_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 69 := by
  exact (cover69.in_block hk hk' hbox hbad).trans_eq rowClasses69_check.1

theorem scaled_count69_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 69 := by
  simpa only [rowClasses69_check.1] using cover69.scaled t hbad

theorem no_cube_rows69_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hmiss : ∀ n ∈ s, ¬8 ∣ n-2 ∧ ¬27 ∣ n-2 ∧ ¬125 ∣ n-2 ∧ ¬343 ∣ n-2)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 4 := by
  have ht := cover69.no_cube_rows hk hk' hbox hmiss hbad
  rw [away_two69] at ht
  exact ht

theorem multiple_eight_no_exception {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hn : 8 ∣ n) (h₃ : ¬27 ∣ n-2) (h₅ : ¬125 ∣ n-2) (h₇ : ¬343 ∣ n-2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  have hm := (cover69.multiple_eight hi hij hj hbad le_rfl (by decide) hn h₃ h₅ h₇).1
  rw [away_two_even8_69] at hm
  exact List.not_mem_nil hm

end Erdos699.CyclicEight
