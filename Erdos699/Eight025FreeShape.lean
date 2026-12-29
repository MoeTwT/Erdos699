module

public import Erdos699.Eight025SeventeenShape

/-! # Sizes of the four free rows when their total is thirteen -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan Conic025

set_option Elab.async false
set_option maxHeartbeats 500000

theorem free_shape {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (he : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) :
    ∀ t ∈ ({3,4,6,7} : Finset ℕ), 2 ≤ (marks n j t).card ∧ (marks n j t).card ≤ 4 := by
  have aux (r : ℕ) (hr' : r ∈ ({3,4,6,7} : Finset ℕ)) :=
    two_marks hij hj hbad (by clear * - hr'; simp at hr'; omega : r < 8) (free hr hr')
  intro t ht
  refine ⟨(aux t ht).1,?_⟩
  by_cases hp : ∃ w ∈ ({3,4,6,7} : Finset ℕ), Paid n j w
  · obtain ⟨w,hw,hpw⟩ := hp
    exact (paid_sizes hij hj hbad hr he hw hpw).2 t ht
  have low (r : ℕ) (hr' : r ∈ ({3,4,6,7} : Finset ℕ)) : 3 ≤ (marks n j r).card := by
    by_contra! hlt
    exact hp ⟨r,hr',(aux r hr').2 (Nat.le_of_lt_succ hlt)⟩
  have h3 := low 3 (by decide)
  have h4 := low 4 (by decide)
  have h6 := low 6 (by decide)
  have h7 := low 7 (by decide)
  clear * - ht he h3 h4 h6 h7
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Quartic025
