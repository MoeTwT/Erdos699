module

public import Erdos699.EightOrders71
public import Erdos699.EightShortClasses
public import Erdos699.EightNarrowRows
public import Erdos699.EightOrd0143

/-!
# The 70 surviving residue classes after excluding the order 0143
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem cover70 : RowCover rowClasses70 := by
  apply cover71.remove 928504
  intro n j hij hj he
  exact order0143 hij hj (he.trans (by decide))

theorem outside_row_classes70_ge_seven {n i j : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : n % 9261000 ∉ rowClasses70) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact cover70.outside hi hij hj hc

theorem short_classes_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (h : n % 45 = 13 ∨ n % 45 = 39 ∨ n % 35 = 24) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  outside_row_classes70_ge_seven hi hij hj (outside_short_classes h)

theorem rows_in_block70_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 70 := by
  exact (cover70.in_block hk hk' hbox hbad).trans_eq rowClasses70_check.1

theorem scaled_count70_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 70 := by
  simpa only [rowClasses70_check.1] using cover70.scaled t hbad

theorem no_cube_rows70_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hmiss : ∀ n ∈ s, ¬8 ∣ n-2 ∧ ¬27 ∣ n-2 ∧ ¬125 ∣ n-2 ∧ ¬343 ∣ n-2)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 5 := by
  have ht := cover70.no_cube_rows hk hk' hbox hmiss hbad
  rw [away_two70] at ht
  exact ht

theorem unique_0413 {n i j k : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) (hn : 8 ∣ n)
    (h₃ : ¬27 ∣ n-2) (h₅ : ¬125 ∣ n-2) (h₇ : ¬343 ∣ n-2) :
    n % 9261000 = 5217376 ∧ residues n k = ⟨0,4,1,3⟩ := by
  obtain ⟨hm,he⟩ := cover70.multiple_eight hi hij hj hbad hk hk' hn h₃ h₅ h₇
  rw [away_two_even8_70, List.mem_singleton] at hm
  refine ⟨hm,?_⟩
  rw [he, hm]
  decide

theorem multiple_eight_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hn : 8 ∣ n) (h₃ : ¬27 ∣ n-2) (h₅ : ¬125 ∣ n-2) (h₇ : ¬343 ∣ n-2)
    (hex : n % 9261000 ≠ 5217376) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  exact hex (unique_0413 hi hij hj hbad le_rfl (by decide) hn h₃ h₅ h₇).1

end Erdos699.CyclicEight
