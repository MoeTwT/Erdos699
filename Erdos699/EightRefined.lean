module

public import Erdos699.EightOrders
public import Erdos699.EightCoincident
public import Erdos699.EightSeventh
public import Erdos699.EightEarlyWeighted

/-!
# A second covering list for the eighth column

When 2 is absent the four positions must be different. A position at 7
then contradicts the two weighted upper bounds, and a position at 6
determines the two primes at the start of the interval.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000000

theorem two_of_last {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hl : ∃ p ∈ indices 8, pos p = 7) : ∃ p ∈ indices 8, pos p = 2 := by
  by_contra! h
  have hc := Late.last_cost hij hj hbad ht hd h hl
  obtain ⟨ha,hb⟩ := weighted_37 (large hij hj hbad) (by omega)
  simp only [Quad.dot] at hc
  omega

def acceptable (w : Quad) : Bool :=
  let l := [w.a,w.b,w.c,w.d]
  decide (2 ∈ l ∨ 4 ∈ l ∨ 5 ∈ l ∨
    (((w.b = 0 ∧ w.d = 1) ∨ (w.b = 1 ∧ w.d = 0)) ∧
     ((w.a = 3 ∧ w.c = 6) ∨ (w.c = 3 ∧ w.a = 6))))

def refined : List Quad := orders.filter acceptable

theorem refined_length : refined.length = 202 := by decide +kernel

theorem refined_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ refined := by
  refine List.mem_filter.mpr ⟨orders_cover hij hj hbad ht hd, ?_⟩
  unfold acceptable
  apply decide_eq_true
  simp only [Quad.pack]
  have mem {p : ℕ} (hp : p ∈ indices 8) : pos p ∈ [pos 2,pos 3,pos 5,pos 7] := by
    rcases four_cases hp with rfl|rfl|rfl|rfl <;> simp
  by_cases h2 : ∃ p ∈ indices 8, pos p = 2
  · obtain ⟨p,hp,he⟩ := h2
    exact Or.inl (he ▸ mem hp)
  right
  by_cases h4 : ∃ p ∈ indices 8, pos p = 4
  · obtain ⟨p,hp,he⟩ := h4
    exact Or.inl (he ▸ mem hp)
  right
  by_cases h5 : ∃ p ∈ indices 8, pos p = 5
  · obtain ⟨p,hp,he⟩ := h5
    exact Or.inl (he ▸ mem hp)
  right
  have hinj : Set.InjOn pos (indices 8) := by
    by_contra h
    apply h2
    rw [← mem_image, collision_positions hij hj hbad ht hd h]
    decide
  have h7 : ¬∃ p ∈ indices 8, pos p = 7 := fun h => h2 (two_of_last hij hj hbad ht hd h)
  push Not at h2 h4 h5 h7
  have h6 : ∃ p ∈ indices 8, 6 ≤ pos p := by
    by_contra! h
    have sub : (indices 8).image pos ⊆ {0,1,3} := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      simp only [mem_insert, mem_singleton]
      specialize h p hp
      specialize h2 p hp
      specialize h4 p hp
      specialize h5 p hp
      omega
    have hc := card_le_card sub
    rw [card_image_iff.mpr hinj] at hc
    exact absurd hc (by decide +kernel)
  obtain ⟨h37,h25⟩ := Late.arranged hij hj hbad ht hd h2 h6
  refine ⟨h37, ?_⟩
  have ha := h7 2 (by decide +kernel)
  have hb := h7 5 (by decide +kernel)
  have ha' := ht 2
  have hb' := ht 5
  omega

end Erdos699.Peaks.Eight
