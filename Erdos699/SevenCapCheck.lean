module

public import Erdos699.TenTail

/-!
# Weighted sums in the three-prime Padé tree

Multiplying each local height and every bound on it by the same
nonnegative integer preserves a certified edge. This lets the ordinary
sum checker verify a prescribed weighted sum.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.CapTree

set_option exponentiation.threshold 1000000

def scaleEdge (w : ℕ → ℕ) (e : Edge) : Edge :=
  (e.1, w e.1 * e.2.1, e.2.2.1, w e.2.2.1 * e.2.2.2)

def starting (w : ℕ → ℕ) : Bounds :=
  [(2,w 2 * 2400),(3,w 3 * 2400),(5,w 5 * 2400)]

theorem checked_weight {n T : ℕ} (hn : 2^524288 ≤ n) (w : ℕ → ℕ)
    {R : List Ten.Row} (hr : R.all Ten.ok = true)
    {extra : List Edge} (he : ∀ e ∈ extra, holds (Ten.level n 7) e)
    (c : Tree) (hc : check ((R.map Ten.edge ++ extra).map (scaleEdge w)) T (starting w) c = true) :
    w 2 * Ten.level n 7 2 + w 3 * Ten.level n 7 3 + w 5 * Ten.level n 7 5 ≤ T := by
  let f := fun p => w p * Ten.level n 7 p
  have hall : ∀ e ∈ (R.map Ten.edge ++ extra).map (scaleEdge w), holds f e := by
    intro e hh
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    have hs : holds (Ten.level n 7) u := by
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨r,hR,rfl⟩ := List.mem_map.mp h
        exact Ten.edge_sound (by decide) hn _ (List.all_eq_true.mp hr _ hR)
      · exact he _ h
    exact hs.imp (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)
  have hn7 : 7 ≤ n := le_trans (by decide +kernel) hn
  have hm (p : ℕ) : f p ≤ w p * 2400 :=
    Nat.mul_le_mul_left _ (Ten.level_max (by decide) hn7 p)
  have hb : ∀ x ∈ starting w, f x.1 ≤ x.2 := by
    intro x hx
    simp only [starting, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm 2
    · exact hm 3
    · exact hm 5
  simpa only [starting, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, f, add_assoc] using check_sound hall (starting w) c hb hc

end Erdos699.Seven
