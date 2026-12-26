module

public import Erdos699.EightRefined
public import Erdos699.EightEarlySix
public import Erdos699.EightFifth

/-!
# Remaining placements of the four prime powers

Without 2 the last occupied position is 4 or 5. In the latter
case the first two positions belong to 3 and 7 in some order.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

def placements : List Quad :=
  refined.filter fun w =>
    let l := [w.a,w.b,w.c,w.d]
    decide (2 ∈ l ∨ 4 ∈ l ∨
      (((w.b = 0 ∧ w.d = 1) ∨ (w.b = 1 ∧ w.d = 0)) ∧
       ((w.a = 3 ∧ w.c = 5) ∨ (w.c = 3 ∧ w.a = 5))))

theorem placements_length : placements.length = 178 := by decide +kernel

theorem placements_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ placements := by
  have hr := refined_cover hij hj hbad ht hd
  refine List.mem_filter.mpr ⟨hr, ?_⟩
  apply decide_eq_true
  simp only [Quad.pack]
  have h := (List.mem_filter.mp hr).2
  unfold acceptable at h
  have ha := of_decide_eq_true h
  simp only [Quad.pack] at ha
  by_cases h2 : 2 ∈ [pos 2,pos 3,pos 5,pos 7]
  · exact Or.inl h2
  rcases ha.resolve_left h2 with h4|h5|⟨h01,h36⟩
  · exact Or.inr (Or.inl h4)
  · have h2' : ∀ p ∈ indices 8, pos p ≠ 2 := by
      intro p hp he
      apply h2
      have hm : pos p ∈ [pos 2,pos 3,pos 5,pos 7] := by
        rcases four_cases hp with rfl|rfl|rfl|rfl <;> simp
      exact he ▸ hm
    have h5' : ∃ p ∈ indices 8, pos p = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h|h|h|h
      · exact ⟨2,by decide,h.symm⟩
      · exact ⟨3,by decide,h.symm⟩
      · exact ⟨5,by decide,h.symm⟩
      · exact ⟨7,by decide,h.symm⟩
    exact Or.inr (Or.inr (Fifth.arranged hij hj hbad ht hd h2' h5'))
  exact (no_0136 hij hj hbad ht hd h01 h36).elim

end Erdos699.Peaks.Eight
