module

public import Erdos699.Eight025Seventeen

/-!
# Equality in the seventeen-point bound

The occupied rows must be singletons. On the other four rows the
only possible sizes, up to order, are 3,3,3,4 or 2,3,4,4. In the
first case none of the four rows admits even a bounded two-label cover.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Conic025 ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem free_sizes {w : ℕ} (f : ℕ → ℕ)
    (h : f 3 + f 4 + f 6 + f 7 = 13)
    (hw : w ∈ ({3,4,6,7} : Finset ℕ)) (h2 : 2 ≤ f w)
    (h3 : ∀ t ∈ ({3,4,6,7} : Finset ℕ), t ≠ w → 3 ≤ f t)
    (h4 : ∀ t u v : ℕ, Cubic025.ordering t u v w → 4 ≤ f t ∨ 4 ≤ f u) :
    f w = 2 ∧ ∀ t ∈ ({3,4,6,7} : Finset ℕ), f t ≤ 4 := by
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · have e4 := h3 4 (by decide) (by decide)
    have e6 := h3 6 (by decide) (by decide)
    have e7 := h3 7 (by decide) (by decide)
    have e46 := h4 4 6 7 (by unfold Cubic025.ordering; decide)
    have e47 := h4 4 7 6 (by unfold Cubic025.ordering; decide)
    have e67 := h4 6 7 4 (by unfold Cubic025.ordering; decide)
    refine ⟨by omega, ?_⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega
  · have e3 := h3 3 (by decide) (by decide)
    have e6 := h3 6 (by decide) (by decide)
    have e7 := h3 7 (by decide) (by decide)
    have e36 := h4 3 6 7 (by unfold Cubic025.ordering; decide)
    have e37 := h4 3 7 6 (by unfold Cubic025.ordering; decide)
    have e67 := h4 6 7 3 (by unfold Cubic025.ordering; decide)
    refine ⟨by omega, ?_⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega
  · have e3 := h3 3 (by decide) (by decide)
    have e4 := h3 4 (by decide) (by decide)
    have e7 := h3 7 (by decide) (by decide)
    have e34 := h4 3 4 7 (by unfold Cubic025.ordering; decide)
    have e37 := h4 3 7 4 (by unfold Cubic025.ordering; decide)
    have e47 := h4 4 7 3 (by unfold Cubic025.ordering; decide)
    refine ⟨by omega, ?_⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega
  · have e3 := h3 3 (by decide) (by decide)
    have e4 := h3 4 (by decide) (by decide)
    have e6 := h3 6 (by decide) (by decide)
    have e34 := h4 3 4 6 (by unfold Cubic025.ordering; decide)
    have e36 := h4 3 6 4 (by unfold Cubic025.ordering; decide)
    have e46 := h4 4 6 3 (by unfold Cubic025.ordering; decide)
    refine ⟨by omega, ?_⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega

theorem paid_sizes {n j w : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (h : (marks n j 3).card + (marks n j 4).card +
      (marks n j 6).card + (marks n j 7).card = 13)
    (hw : w ∈ ({3,4,6,7} : Finset ℕ)) (hp : Paid n j w) :
    (marks n j w).card = 2 ∧ ∀ t ∈ ({3,4,6,7} : Finset ℕ), (marks n j t).card ≤ 4 := by
  have hn (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hne : t ≠ w) : ¬Paid n j t :=
    fun htp => not_both_paid hij hj hbad hr ht hw hne htp hp
  apply free_sizes (fun t => (marks n j t).card) h hw
    (two_marks hij hj hbad (by simp at hw; omega : w < 8) (free hr hw)).1
  · intro t ht hne
    by_contra! hlt
    exact hn t ht hne ((two_marks hij hj hbad (by simp at ht; omega : t < 8)
      (free hr ht)).2 (Nat.le_of_lt_succ hlt))
  intro t u v ho
  by_contra! hsmall
  have ho' := ho
  unfold Cubic025.ordering at ho'
  have tm : t ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
  have um : u ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
  have vm : v ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
  obtain ⟨A,ha⟩ := Cubic025.supported_of_three_marks hij hj hbad hr tm (hn t tm (by omega))
    (Nat.le_of_lt_succ hsmall.1)
  obtain ⟨B,hb⟩ := Cubic025.supported_of_three_marks hij hj hbad hr um (hn u um (by omega))
    (Nat.le_of_lt_succ hsmall.2)
  obtain ⟨C,hc⟩ := Cubic025.rich_of_not_paid hij hj hbad hr vm (hn v vm (by omega))
  exact Cubic025.cubic_paid_absurd hij hj hbad hr ho ha hb hc hp

theorem equality_shape {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : markCount n j = 17) :
    (∀ t ∈ ({0,1,2,5} : Finset ℕ), (marks n j t).card = 1) ∧
    (marks n j 3).card + (marks n j 4).card + (marks n j 6).card + (marks n j 7).card = 13 ∧
    ∀ t ∈ ({3,4,6,7} : Finset ℕ), 2 ≤ (marks n j t).card ∧ (marks n j t).card ≤ 4 ∧
      (Paid n j t ↔ (marks n j t).card = 2) := by
  have h1 (t : ℕ) (ht : t < 8) := one_mark hij hj hbad ht
  have ha := h1 0 (by decide)
  have hb := h1 1 (by decide)
  have hc := h1 2 (by decide)
  have hd := h1 5 (by decide)
  have h := thirteen_free hij hj hbad hr
  simp only [markCount,sum_range_succ,sum_range_zero] at he
  have heq : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13 := by omega
  refine ⟨?_,heq,?_⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega
  intro t ht
  have h2 := two_marks hij hj hbad (by simp at ht; omega : t < 8) (free hr ht)
  refine ⟨h2.1,?_,fun hp => (paid_sizes hij hj hbad hr heq ht hp).1,fun h => h2.2 h.le⟩
  by_cases hp : ∃ w ∈ ({3,4,6,7} : Finset ℕ), Paid n j w
  · obtain ⟨w,hw,hp⟩ := hp
    exact (paid_sizes hij hj hbad hr heq hw hp).2 t ht
  have low (r : ℕ) (hm : r ∈ ({3,4,6,7} : Finset ℕ)) : 3 ≤ (marks n j r).card := by
    by_contra! hs
    exact hp ⟨r,hm,(two_marks hij hj hbad (by simp at hm; omega : r < 8)
      (free hr hm)).2 (Nat.le_of_lt_succ hs)⟩
  have h3 := low 3 (by decide)
  have h4 := low 4 (by decide)
  have h6 := low 6 (by decide)
  have h7 := low 7 (by decide)
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Quartic025
