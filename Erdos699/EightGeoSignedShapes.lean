module

public import Erdos699.EightGeoSignedGroups
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The two possible free-row shapes at twenty-four marks

Without a small equation the four free rows consist either of two
fours and two fives, or one four and three fives.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Solo ShortSpan TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

private theorem second_four (hF : (freeSet n j).card = 19)
    (h3 : (rowPoints n j 3).card = 4)
    (hl : ∀ t ∈ frees, 4 ≤ (rowPoints n j t).card)
    {u : ℕ} (hu : u ∈ ({4,6,7} : Finset ℕ)) (h6 : 6 ≤ (rowPoints n j u).card) :
    ∃ t ∈ ({4,6,7} : Finset ℕ), (rowPoints n j t).card = 4 := by
  by_contra! h
  have h4 := h 4 (by decide)
  have h6' := h 6 (by decide)
  have h7 := h 7 (by decide)
  have l4 := hl 4 (by decide)
  have l6 := hl 6 (by decide)
  have l7 := hl 7 (by decide)
  rw [f_card] at hF
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> omega

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem split24 (hc : strongCount n j = 24) (hne : ¬Root20 n j) :
    Split (score n j) (freeSet n j) (occupiedPoints n j) := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  refine ⟨?_,free_low hij hj hbad hp,?_,?_,free_rows_split n j⟩
  · rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,hc]
  · have hb := occupiedPoints_le hij hj hbad
    have hw := mass_log (by omega : 1 < n) (occupiedPoints_weight hij hj hbad hp)
    unfold massOf
    clear * - hb hw
    omega
  intro k hk c z h ht
  rw [free_rows_union] at h
  obtain ⟨m,hm,hw⟩ := h
  exact hw.trans (equation_bound hij hj hbad hp hne hk m (hm.trans ht))

private theorem free_counts24 (a : Split (score n j) (freeSet n j) (occupiedPoints n j)) :
    ((freeSet n j).card = 18 ∨ (freeSet n j).card = 19) ∧
    (rowPoints n j 3).card = 4 ∧
    ∀ t ∈ frees, 4 ≤ (rowPoints n j t).card := by
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hocc : 4 ≤ (occupiedPoints n j).card := by
    have h := occupiedPoints_sum (fun _ => 1) n j
    simp only [sum_const,smul_eq_mul,mul_one] at h
    rw [h]
    exact (show 4 = ∑ _t ∈ ({0,1,2,5} : Finset ℕ), 1 by decide +kernel).trans_le
      (sum_le_sum fun t ht => strong_one hij hj hbad hp (by simp at ht;omega))
  have lo : 18 ≤ (freeSet n j).card := by
    by_contra! h
    by_cases he : (freeSet n j).card = 17
    · exact a.seventeen he
    exact a.few (by omega)
  have hi : (freeSet n j).card ≤ 20 := by have := a.total;omega
  have hl (t) (ht : t ∈ frees) : 4 ≤ (rowPoints n j t).card := by
    by_contra! h
    apply a.short lo hi (part ht) (Nat.le_of_lt_succ h)
    have hw := row_low hij hj hbad hp ht
    have ht' : t < 8 := by simp [frees] at ht;omega
    unfold massOf
    clear * - hw ht'
    generalize (∑ p ∈ rowPoints n j t, score n j p) = v at hw ⊢
    omega
  have h3 := le_antisymm (rowPoints_le hij hj hbad (by decide : 3 < 8)) (hl 3 (by decide))
  refine ⟨?_,h3,hl⟩
  by_contra! h
  apply a.twenty (by omega) (part (by decide : 3 ∈ frees)) h3
  have hw := row_low hij hj hbad hp (by decide : 3 ∈ frees)
  rw [h3] at hw
  unfold massOf
  clear * - hw
  omega

private theorem upper24 (a : Split (score n j) (freeSet n j) (occupiedPoints n j))
    (hf : (freeSet n j).card = 18 ∨ (freeSet n j).card = 19)
    (h3 : (rowPoints n j 3).card = 4)
    (hl : ∀ t ∈ frees, 4 ≤ (rowPoints n j t).card) :
    ∀ u ∈ ({4,6,7} : Finset ℕ), (rowPoints n j u).card ≤ 5 := by
  intro u hu
  by_contra! h6
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  have hu' : u ∈ frees := mem_insert_of_mem hu
  have hw := row_high hij hj hbad hp (by simp at hu;omega : u < 8)
  rcases hf with h|h
  · exact a.long18 h (part hu') h6 hw
  obtain ⟨t,ht,he⟩ := second_four h h3 hl hu h6
  have ht' : t ∈ frees := mem_insert_of_mem ht
  have htu : t ≠ u := by intro e;subst t;omega
  have h3t : 3 ≠ t := by simp at ht;omega
  have h3u : 3 ≠ u := by simp at hu;omega
  refine a.long19 h (part hu') h6 hw (part (by decide : 3 ∈ frees)) h3 ?_ (part ht') he ?_
    (row_disjoint h3t) (row_disjoint h3u) (row_disjoint htu)
  · have hwt := row_low hij hj hbad hp (by decide : 3 ∈ frees)
    rw [h3] at hwt
    unfold massOf
    clear * - hwt
    omega
  have hwt := row_low hij hj hbad hp ht'
  rw [he] at hwt
  have hlt : t < 8 := by simp at ht;omega
  unfold massOf
  clear * - hwt hlt
  generalize (∑ p ∈ rowPoints n j t, score n j p) = v at hwt ⊢
  omega

theorem remaining24 (hc : strongCount n j = 24) (hne : ¬ Root20 n j) :
    ((occupiedPoints n j).card = 6 ∧ (freeSet n j).card = 18 ∧ (rowPoints n j 3).card = 4 ∧
      ∀ t ∈ ({4,6,7} : Finset ℕ), 4 ≤ (rowPoints n j t).card ∧ (rowPoints n j t).card ≤ 5) ∨
    ((occupiedPoints n j).card = 5 ∧ (rowPoints n j 3).card = 4 ∧
      ∀ t ∈ ({4,6,7} : Finset ℕ), (rowPoints n j t).card = 5) := by
  have a := split24 hij hj hbad hr hc hne
  obtain ⟨hf,h3,hl⟩ := free_counts24 hij hj hbad hr a
  have hu := upper24 hij hj hbad hr a hf h3 hl
  have hn := a.total
  rcases hf with h|h
  · exact Or.inl ⟨by omega,h,h3,fun t ht => ⟨hl t (mem_insert_of_mem ht),hu t ht⟩⟩
  refine Or.inr ⟨by omega,h3,?_⟩
  intro t ht
  have h4 := hu 4 (by decide)
  have h6 := hu 6 (by decide)
  have h7 := hu 7 (by decide)
  rw [f_card] at h
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> omega

end Erdos699.Peaks.Eight.Quint.TwentyFour
