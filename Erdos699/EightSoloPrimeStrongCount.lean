module

public import Erdos699.EightSoloCurveStrong
public import Erdos699.EightSoloPrimeStrong
public import Erdos699.Eight025SingleMark

/-!
# Counting strong marks when the total is at most eighteen

All eight rows carry some strong mark. The four occupied rows therefore
have either four or five strong marks in total, and the four free rows
have thirteen or fourteen. The line bound gives at most four per row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots ShortSpan PairMass LineCover Quartic025

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

variable {n j t : ℕ}

theorem strong_one (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ht : t < 8) :
    1 ≤ (strongMarks n j t).card := by
  obtain ⟨s,hm,_,hg⟩ := visible_mark hij hj hbad hr ht
  exact card_pos.mpr ⟨s,mem_filter.mpr ⟨hm,(Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 1997 ≤ 15374)).trans_lt hg⟩⟩

theorem strong_split (n j : ℕ) :
    strongCount n j = (∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card) +
      ∑ t ∈ ({0,1,2,5} : Finset ℕ), (strongMarks n j t).card := by
  unfold strongCount
  rw [← sum_union (by decide), show ({3,4,6,7} : Finset ℕ) ∪ {0,1,2,5} = range 8 by decide]

theorem strong_free_le (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j ≤ 18) :
    (∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card) ≤ 14 := by
  have h4 : 4 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), (strongMarks n j t).card := by
    apply le_trans (b:=∑ _t ∈ ({0,1,2,5} : Finset ℕ), 1) (by decide +kernel)
    exact sum_le_sum fun t ht => strong_one hij hj hbad hr (by simp at ht; omega)
  rw [strong_split] at hcount
  omega

theorem strong_occupied_le (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j ≤ 18) :
    (∑ t ∈ ({0,1,2,5} : Finset ℕ), (strongMarks n j t).card) ≤ 5 := by
  have := strong_free_total hij hj hbad hr
  rw [strong_split] at hcount
  omega

theorem strong_row_le (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j ≤ 18) (ht : t < 8) :
    (strongMarks n j t).card ≤ 4 := by
  rcases Nat.eq_zero_or_pos t with rfl|ht1
  · have hsub : strongMarks n j 0 ⊆ {0} := fun _ hs => mem_singleton.mpr
      (Nat.eq_zero_of_le_zero (mark_le hij hj hbad ht (mem_filter.mp hs).1))
    exact (card_le_card hsub).trans (by simp)
  let L : Line := ((t,0),(t,1))
  have hv : valid L := ⟨ht,Nat.zero_le _,ht,ht1,by simp [L]⟩
  have hsub : strongMarks n j t ⊆ (strongMarks n j t).filter fun s => hit t s L := by
    intro s hs
    exact mem_filter.mpr ⟨hs,by simp [hit,L,Nat.add_comm]⟩
  have ha := single_le_sum (s:=range 8)
    (f:=fun u => ((strongMarks n j u).filter fun s => hit u s L).card)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr ht)
  have h := (Nat.add_le_add_right ((card_le_card hsub).trans ha) 14).trans
    ((strong_line_bound hij hj hbad hr hv).trans hcount)
  omega

end Erdos699.Peaks.Eight.Solo
