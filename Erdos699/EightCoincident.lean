module

public import Erdos699.EightGap
public import Erdos699.EightEarlyCoincident

/-!
# Any repetition forces exactly the positions 0, 1 and 2
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

theorem collision_positions {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hc : ¬Set.InjOn pos (indices 8)) :
    (indices 8).image pos = {0,1,2} := by
  have hcard : ((indices 8).image pos).card < 4 := by
    rw [← show (indices 8).card = 4 by decide +kernel]
    exact lt_of_le_of_ne card_image_le (fun heq => hc (card_image_iff.mp heq))
  obtain ⟨p,hp,h0⟩ := zero_occupied hij hj hbad ht hd
  obtain ⟨q,hq,h1⟩ := one_occupied hij hj hbad ht hd
  obtain ⟨r,hr,he⟩ := two_or_three hij hj hbad ht hd
  have eq {t : ℕ} (ht : pos r = t) (ht2 : 2 ≤ t) :
      (indices 8).image pos = {0,1,t} := by
    have hsize : ({0,1,t} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp only [mem_insert, mem_singleton]; omega
    symm
    apply eq_of_subset_of_card_le _ (by omega)
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact mem_image.mpr ⟨p,hp,h0⟩
    · exact mem_image.mpr ⟨q,hq,h1⟩
    · exact mem_image.mpr ⟨r,hr,ht⟩
  rcases he with h|h
  · exact eq h (by decide)
  have h013 := eq h (by decide)
  have hu := collision_sum hij hj hbad ht hd hc
  have hl := gap_sum hij hj hbad ht hd (by
    intro a ha
    have hm := mem_image_of_mem pos ha
    rw [h013] at hm
    simp only [mem_insert, mem_singleton] at hm
    omega)
  omega

end Erdos699.Peaks.Eight
