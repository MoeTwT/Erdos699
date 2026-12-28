module

public import Erdos699.EightProfileRefined
public import Erdos699.EightProfileCount7420
public import Erdos699.EightOrd0162Upper
public import Erdos699.EightOrd0162Prices

/-!
# At most 5854 exceptional rows for indices at least seven

The determinant inequalities for 0162 and 0413 are available at every
placement, so the refined calculation applies to every exceptional row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed.Refined
open Finset Slots Nine ProductTree

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1000000000

theorem tables_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    Valid Ord0413.table (levels n) ∧ Valid extra (levels n) ∧
      Valid Ord0162.table (levels n) := by
  obtain ⟨ho,he⟩ := table_of_failure hij hj hbad
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  exact ⟨ho,he,Ord0162.valid hin (Ord0162.proved_prices hin)⟩

theorem count {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ 5854 := by
  refine count_of_table ?_ hbad
  intro n hn
  obtain ⟨j,hij,hj,h⟩ := hbad n hn
  exact tables_of_failure hij hj h

theorem count_ge_seven {s : Finset ℕ}
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 5854 := by
  apply count
  intro n hn
  obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
  obtain rfl := failure_ge_seven hi hij hj h
  exact ⟨j,hij,hj,h⟩

end Erdos699.Peaks.Eight.ProfileSpeed.Refined
