module

public import Erdos699.EightSoloPrimeStrongCount
public import Erdos699.EightSoloRowWitness
import all Erdos699.Eight025SmallQuarticDivide
import all Erdos699.Eight025SmallQuarticTools
import Mathlib.Data.Finset.Max

/-!
# Completing the free rows to four ordered roots

Four different labels need no repetition. For three labels we repeat
one singularity. For two labels we either repeat each of two singularities
or give multiplicity three to a triple point.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n j t : ℕ}

private theorem pull_min {S : Finset ℕ} {m : ℕ} (h : S.card = m+1) :
    ∃ a A, A.card = m ∧ (∀ b ∈ A, a < b) ∧ S = insert a A := by
  have hp : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hp
  have ha : a ∈ S := min'_mem S hp
  refine ⟨a,S.erase a,by rw [card_erase_of_mem ha,h,Nat.add_sub_cancel],?_,
    (insert_erase ha).symm⟩
  intro b hb
  obtain ⟨hne,hm⟩ := mem_erase.mp hb
  exact lt_of_le_of_ne (min'_le S b hm) hne.symm

private theorem ordered_pair {S : Finset ℕ} (h : S.card = 2) :
    ∃ a b, a < b ∧ S = {a,b} := by
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hne with hab|hba
  · exact ⟨a,b,hab,rfl⟩
  exact ⟨b,a,hba,pair_comm ..⟩

private theorem ordered_triple {S : Finset ℕ} (h : S.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ S = {a,b,c} := by
  obtain ⟨a,A,hA,ha,rfl⟩ := pull_min (m:=2) h
  obtain ⟨b,c,hbc,rfl⟩ := ordered_pair hA
  exact ⟨a,b,c,ha b (mem_insert_self ..),hbc,rfl⟩

private theorem ordered_four {S : Finset ℕ} (h : S.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ S = {a,b,c,d} := by
  obtain ⟨a,A,hA,ha,rfl⟩ := pull_min (m:=3) h
  obtain ⟨b,c,d,hbc,hcd,rfl⟩ := ordered_triple hA
  exact ⟨a,b,c,d,ha b (mem_insert_self ..),hbc,hcd,rfl⟩

theorem curve_row_le (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : SmallCurve P n j) (ht : t < 8) : (strongMarks n j t).card ≤ 4 := by
  by_contra! h
  have hd : Poly.determined 4 (P.val t) := Poly.quartic _ _ _ _ _
  have hz : ∀ y : ℤ, P.val t y = 0 := hd (strongMarks n j t) h
    (fun s hs => hc.2.2.2 t ht s (strong_to_large hij hj hbad t hs))
  unfold Poly.val at hz
  exact hc.1 (Poly.recover hz).1

theorem strong_row_witness (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    ∃ R : Roots, RowWitness P n j t R := by
  have ht8 : t < 8 := by simp at ht; omega
  have bound (s : ℕ) (hs : s ∈ strongMarks n j t) : s ≤ t :=
    mark_le hij hj hbad ht8 (mem_filter.mp hs).1
  have h2 := strong_two hij hj hbad hr ht
  have h4 := curve_row_le P hij hj hbad hc ht8
  rcases (show (strongMarks n j t).card = 2 ∨ (strongMarks n j t).card = 3 ∨
      (strongMarks n j t).card = 4 by omega) with h|h|h
  · obtain ⟨a,b,hab,heq⟩ := ordered_pair h
    have hb := bound b (by simp [heq])
    rcases strong_double_row P hij hj hbad hr hc ht h.le with
      ⟨s,hs,u,hu,hne,h1,h2⟩|⟨s,hs,h3⟩
    · have hp : Singular P t a ∧ Singular P t b := by
        simp only [heq,mem_insert,mem_singleton] at hs hu
        rcases hs with rfl|rfl <;> rcases hu with rfl|rfl
        · exact (hne rfl).elim
        · exact ⟨h1,h2⟩
        · exact ⟨h2,h1⟩
        · exact (hne rfl).elim
      exact ⟨⟨a,a,b,b⟩,le_rfl,hab.le,le_rfl,hb,by simp [Roots.labels,heq],
        fun _ => hp.1,fun h => (hab.ne h).elim,fun _ => hp.2,
        fun h => (hab.ne h).elim,fun h => (hab.ne h).elim⟩
    simp only [heq,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact ⟨⟨s,s,s,b⟩,le_rfl,le_rfl,hab.le,hb,by simp [Roots.labels,heq],
        fun _ => h3.1,fun _ => h3.1,fun h => (hab.ne h).elim,
        fun _ => h3,fun h => (hab.ne h).elim⟩
    exact ⟨⟨a,s,s,s⟩,hab.le,le_rfl,le_rfl,hb,by simp [Roots.labels,heq],
      fun h => (hab.ne h).elim,fun _ => h3.1,fun _ => h3.1,
      fun h => (hab.ne h).elim,fun _ => h3⟩
  · obtain ⟨a,b,c,hab,hbc,heq⟩ := ordered_triple h
    have hct := bound c (by simp [heq])
    obtain ⟨s,hs,h1⟩ := strong_singular P hij hj hbad hr hc ht h.le
    simp only [heq,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨⟨s,s,b,c⟩,le_rfl,hab.le,hbc.le,hct,by simp [Roots.labels,heq],
        fun _ => h1,fun h => (hab.ne h).elim,fun h => (hbc.ne h).elim,
        fun h => (hab.ne h).elim,fun h => ((hab.trans hbc).ne h).elim⟩
    · exact ⟨⟨a,s,s,c⟩,hab.le,le_rfl,hbc.le,hct,by simp [Roots.labels,heq],
        fun h => (hab.ne h).elim,fun _ => h1,fun h => (hbc.ne h).elim,
        fun h => (hab.ne h).elim,fun h => (hbc.ne h).elim⟩
    exact ⟨⟨a,b,s,s⟩,hab.le,hbc.le,le_rfl,hct,by simp [Roots.labels,heq],
      fun h => (hab.ne h).elim,fun h => (hbc.ne h).elim,fun _ => h1,
      fun h => ((hab.trans hbc).ne h).elim,fun h => (hbc.ne h).elim⟩
  obtain ⟨a,b,c,d,hab,hbc,hcd,heq⟩ := ordered_four h
  exact ⟨⟨a,b,c,d⟩,hab.le,hbc.le,hcd.le,bound d (by simp [heq]),heq.symm,
    fun h => (hab.ne h).elim,fun h => (hbc.ne h).elim,fun h => (hcd.ne h).elim,
    fun h => ((hab.trans hbc).ne h).elim,fun h => ((hbc.trans hcd).ne h).elim⟩

end Erdos699.Peaks.Eight.Solo
