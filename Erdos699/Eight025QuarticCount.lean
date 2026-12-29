module

public import Erdos699.Eight025Sixteen
public import Erdos699.EightGridMarks

/-!
# Four rows with at most twelve distinct marks

A row covered by two labels would leave two complete triples
and a third row with at least three large labels. The cubic excludes
this arrangement. Thus each of the four rows is a complete triple.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan Conic025 Cubic025

set_option Elab.async false
set_option maxHeartbeats 2200000

private theorem select (f : ℕ → ℕ) {w : ℕ} (h : f 3 + f 4 + f 6 + f 7 ≤ 12)
    (hw : w ∈ ({3,4,6,7} : Finset ℕ)) (hw2 : 2 ≤ f w)
    (hu : ∀ t ∈ ({3,4,6,7} : Finset ℕ), t ≠ w → 3 ≤ f t) :
    ∃ t u v, Cubic025.ordering t u v w ∧ f t ≤ 3 ∧ f u ≤ 3 := by
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · have h4 := hu 4 (by decide) (by decide)
    have h6 := hu 6 (by decide) (by decide)
    have h7 := hu 7 (by decide) (by decide)
    by_cases ha : f 4 ≤ 3
    · by_cases hb : f 6 ≤ 3
      · exact ⟨4,6,7,by unfold Cubic025.ordering; decide,ha,hb⟩
      exact ⟨4,7,6,by unfold Cubic025.ordering; decide,ha,by omega⟩
    exact ⟨6,7,4,by unfold Cubic025.ordering; decide,by omega,by omega⟩
  · have h3 := hu 3 (by decide) (by decide)
    have h6 := hu 6 (by decide) (by decide)
    have h7 := hu 7 (by decide) (by decide)
    by_cases ha : f 3 ≤ 3
    · by_cases hb : f 6 ≤ 3
      · exact ⟨3,6,7,by unfold Cubic025.ordering; decide,ha,hb⟩
      exact ⟨3,7,6,by unfold Cubic025.ordering; decide,ha,by omega⟩
    exact ⟨6,7,3,by unfold Cubic025.ordering; decide,by omega,by omega⟩
  · have h3 := hu 3 (by decide) (by decide)
    have h4 := hu 4 (by decide) (by decide)
    have h7 := hu 7 (by decide) (by decide)
    by_cases ha : f 3 ≤ 3
    · by_cases hb : f 4 ≤ 3
      · exact ⟨3,4,7,by unfold Cubic025.ordering; decide,ha,hb⟩
      exact ⟨3,7,4,by unfold Cubic025.ordering; decide,ha,by omega⟩
    exact ⟨4,7,3,by unfold Cubic025.ordering; decide,by omega,by omega⟩
  · have h3 := hu 3 (by decide) (by decide)
    have h4 := hu 4 (by decide) (by decide)
    have h6 := hu 6 (by decide) (by decide)
    by_cases ha : f 3 ≤ 3
    · by_cases hb : f 4 ≤ 3
      · exact ⟨3,4,6,by unfold Cubic025.ordering; decide,ha,hb⟩
      exact ⟨3,6,4,by unfold Cubic025.ordering; decide,ha,by omega⟩
    exact ⟨4,6,3,by unfold Cubic025.ordering; decide,by omega,by omega⟩

theorem four_triples {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (h : (marks n j 3).card + (marks n j 4).card +
      (marks n j 6).card + (marks n j 7).card ≤ 12) :
    ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∃ A, Supported n j t A := by
  have unpaid (w : ℕ) (hw : w ∈ ({3,4,6,7} : Finset ℕ)) : ¬Paid n j w := by
    intro hp
    have h2 := (two_marks hij hj hbad (by simp at hw; omega : w < 8) (free hr hw)).1
    have hn (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hne : t ≠ w) : ¬Paid n j t :=
      fun htp => not_both_paid hij hj hbad hr ht hw hne htp hp
    have h3 (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hne : t ≠ w) :
        3 ≤ (marks n j t).card := by
      by_contra! hlt
      exact hn t ht hne ((two_marks hij hj hbad (by simp at ht; omega : t < 8)
        (free hr ht)).2 (Nat.le_of_lt_succ hlt))
    obtain ⟨t,u,v,ho,ht,hu⟩ := select (fun k ↦ (marks n j k).card) h hw h2 h3
    have ho' := ho
    unfold Cubic025.ordering at ho'
    have tm : t ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
    have um : u ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
    have vm : v ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
    obtain ⟨A,ha⟩ := supported_of_three_marks hij hj hbad hr tm (hn t tm (by omega)) ht
    obtain ⟨B,hb⟩ := supported_of_three_marks hij hj hbad hr um (hn u um (by omega)) hu
    obtain ⟨C,hc⟩ := rich_of_not_paid hij hj hbad hr vm (hn v vm (by omega))
    exact cubic_paid_absurd hij hj hbad hr ho ha hb hc hp
  have h3 (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) : 3 ≤ (marks n j t).card := by
    by_contra! hlt
    exact unpaid t ht ((two_marks hij hj hbad (by simp at ht; omega : t < 8)
        (free hr ht)).2 (Nat.le_of_lt_succ hlt))
  intro t ht
  apply supported_of_three_marks hij hj hbad hr ht (unpaid t ht)
  have ha := h3 3 (by decide)
  have hb := h3 4 (by decide)
  have hc := h3 6 (by decide)
  have hd := h3 7 (by decide)
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Quartic025
