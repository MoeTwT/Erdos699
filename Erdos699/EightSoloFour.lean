module

public import Erdos699.EightSoloPaid
public import Erdos699.EightSoloQuartic

/-!
# Some free row must contain four large residue points

If a two-label row exists, no other row can have that property, so
the other three supply the cubic test. Otherwise all four supply
the quartic test. Both tests tolerate the omitted small divisors.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Cubic025 Conic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem order_last {w : ℕ} (hw : w ∈ ({3,4,6,7} : Finset ℕ)) :
    ∃ t u v, Cubic025.ordering t u v w := by
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact ⟨4,6,7,by unfold Cubic025.ordering; decide⟩
  · exact ⟨3,6,7,by unfold Cubic025.ordering; decide⟩
  · exact ⟨3,4,7,by unfold Cubic025.ordering; decide⟩
  exact ⟨3,4,6,by unfold Cubic025.ordering; decide⟩

variable {n j : ℕ}

theorem four_free (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), 4 ≤ (largeMarks n j t).card := by
  by_contra! h
  have tri (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hn : ¬Paid n j t) :
      ∃ A, Covers n j t A := cover_three hij hj hbad hr ht hn (Nat.le_of_lt_succ (h t ht))
  have none (w : ℕ) (hw : w ∈ ({3,4,6,7} : Finset ℕ)) : ¬Paid n j w := by
    intro hp
    obtain ⟨t,u,v,ho⟩ := order_last hw
    have ho' := ho
    unfold Cubic025.ordering at ho'
    have ht : t ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
    have hu : u ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
    have hv : v ∈ ({3,4,6,7} : Finset ℕ) := by simp; omega
    have hn := fun (r : ℕ) (hm : r ∈ ({3,4,6,7} : Finset ℕ)) (hne : w ≠ r) =>
      not_both_paid hij hj hbad hr hw hm hne hp
    obtain ⟨A,ha⟩ := tri t ht (hn t ht (by omega))
    obtain ⟨B,hb⟩ := tri u hu (hn u hu (by omega))
    obtain ⟨C,hc⟩ := rich_of_not_paid hij hj hbad hr hv (hn v hv (by omega))
    exact paid_absurd hij hj hbad hr ho ha hb hc hp
  obtain ⟨A,ha⟩ := tri 3 (by decide) (none 3 (by decide))
  obtain ⟨B,hb⟩ := tri 4 (by decide) (none 4 (by decide))
  obtain ⟨C,hc⟩ := tri 6 (by decide) (none 6 (by decide))
  obtain ⟨D,hd⟩ := tri 7 (by decide) (none 7 (by decide))
  exact four_absurd hij hj hbad hr ha hb hc hd

theorem four_large (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card := by
  obtain ⟨t,ht,h4⟩ := four_free hij hj hbad hr
  exact ⟨t,by simp at ht; omega,h4⟩

end Erdos699.Peaks.Eight.Solo
