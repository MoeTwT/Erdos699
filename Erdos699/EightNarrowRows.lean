module

public import Erdos699.EightFilteredCover

/-!
# Counting rows without a large small-prime power at the third position

At position two, the four moduli to test are 8, 27, 125 and 343.
The interval count remains valid for lengths up to 210^1500000.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

variable {L : List ℕ}

theorem RowCover.no_cube_rows (hc : RowCover L)
    {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hmiss : ∀ n ∈ s, ¬8 ∣ n-2 ∧ ¬27 ∣ n-2 ∧ ¬125 ∣ n-2 ∧ ¬343 ∣ n-2)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ (L.filter missesTwo).length := by
  refine hc.filtered_count missesTwo hk hk' hbox ?_ hbad
  intro n hn
  obtain ⟨i,j,hi,hij,hj,_⟩ := hbad n hn
  exact (missesTwo_iff (by omega : 2 ≤ n)).2 (hmiss n hn)

theorem RowCover.multiple_eight (hc : RowCover L) {n i j k : ℕ}
    (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) (hn : 8 ∣ n)
    (h₃ : ¬27 ∣ n-2) (h₅ : ¬125 ∣ n-2) (h₇ : ¬343 ∣ n-2) :
    n % 9261000 ∈ L.filter (fun r => missesTwo r && decide (r % 8 = 0)) ∧
    residues n k = residues (n % 9261000) 3 := by
  obtain rfl := failure_ge_seven hi hij hj hbad
  obtain ⟨hm,he⟩ := hc.at_level hij hj hbad hk hk'
  refine ⟨List.mem_filter.mpr ⟨hm,?_⟩,he⟩
  simp only [Bool.and_eq_true]
  refine ⟨(missesTwo_iff (by omega : 2 ≤ n)).2 ⟨by omega,h₃,h₅,h₇⟩,?_⟩
  rw [decide_eq_true_eq, Nat.mod_mod_of_dvd n (by decide : 8 ∣ 9261000)]
  exact Nat.mod_eq_zero_of_dvd hn

end Erdos699.CyclicEight
