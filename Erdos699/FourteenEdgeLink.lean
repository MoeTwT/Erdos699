module

public import Erdos699.FourteenTree
public import Erdos699.FourteenPair

/-!
# From truncated Padé estimates to edges

A numerical row can certify several different splits, in either order.
The threshold of the common divisor estimate can be smaller than the
index used in the numerical comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen

set_option exponentiation.threshold 1000000

theorem common_one (r : Erdos699.Seven.JointPade.Seed) (h : r.L = 1) : r.common := by
  intro k e _ _
  exact ⟨1, 1, by decide, by simp [h], by simp, by simp⟩

theorem common_from (r : Erdos699.Seven.JointPade.Seed) {t : ℕ}
    (f : ∀ {k e : ℕ}, t ≤ k → e ≤ 1 → ∀ A B D : ℤ,
      Pade.Slot.common (r.x*k) (r.y*k+e) (r.z*k) (r.L^k) A B D)
    (ht : t ≤ r.t) : r.common := by
  intro k e hk he
  exact f (ht.trans hk) he _ _ _

theorem holds_pair {n h : ℕ} (r : Erdos699.Seven.JointPade.Pair)
    (hn : 2^h ≤ n) (hn14 : 14 ≤ n) (hr : r.numeric 1000000 h) (hc : r.seed.common)
    (u v : ℕ) (he : r.seed.C ≤ min u r.left.cap + min v r.right.cap) :
    holds n (r.left.p, r.right.p, u, v) :=
  pair_edge r hn hn14 hr hc he

theorem holds_swap {n p q u v : ℕ} (he : holds n (p, q, u, v)) :
    holds n (q, p, v, u) :=
  Or.symm he

theorem holds_nil {n : ℕ} : Holds n [] := by
  intro e he
  cases he

theorem holds_cons {n : ℕ} {e : Edge} {E : List Edge} (he : holds n e) (hE : Holds n E) :
    Holds n (e :: E) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | h
  · exact he
  · exact hE a h

theorem holds_append {n : ℕ} {E F : List Edge} (hE : Holds n E) (hF : Holds n F) :
    Holds n (E ++ F) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hE a) (hF a)

end Erdos699.Peaks.Fourteen
