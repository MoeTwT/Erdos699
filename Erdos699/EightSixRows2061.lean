module

public import Erdos699.EightAdaptiveGap
public import Erdos699.EightOrder2071

/-!
# Six possible exceptional rows across the two progressions

On the progression corresponding to 2071 there are no exceptions.
On the other progression, every exceptional pair with first index at
least seven has first index eight. Count distinct rows, allowing both
indices to depend on the row.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

theorem six_rows_ge_seven {s : Finset ℕ}
    (hr : ∀ n ∈ s, n % 9261000 = 7729506 ∨ n % 9261000 = 468882)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 6 := by
  apply Adaptive.count2061
  · intro n hn
    rcases hr n hn with he|he
    · unfold residues
      rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
          ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
          ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
          ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000), he]
      decide
    · obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
      exact (h (progression2071 hi hij hj he)).elim
  · intro n hn
    obtain ⟨i,j,hi,hij,hj,h⟩ := hbad n hn
    obtain rfl := failure_ge_seven hi hij hj h
    exact ⟨j,hij,hj,h⟩

end Erdos699.CyclicEight
