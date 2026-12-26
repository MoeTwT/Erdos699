module

public import Erdos699.NineWeight

/-!
# Nonnegative combinations of truncated bounds in column nine

A row bounds a sum of four capped products by a strict integer threshold.
The checker recomputes each excess at the upper corner of the box. Only
the multipliers and the denominator need to come from a search.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Combine

def diff (A x : Quad) : Quad := ⟨A.a - x.a, A.b - x.b, A.c - x.c, A.d - x.d⟩

def plus (u v : Quad) : Quad := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩

def scale (d : ℕ) (v : Quad) : Quad := ⟨d * v.a, d * v.b, d * v.c, d * v.d⟩

private theorem dot_comm (u v : Quad) : u.dot v = v.dot u := by
  simp only [Quad.dot, Nat.mul_comm]

private theorem plus_dot (u v x : Quad) : (plus u v).dot x = u.dot x + v.dot x := by
  simp only [plus, Quad.dot, Nat.add_mul]
  omega

private theorem scale_dot (d : ℕ) (v x : Quad) : (scale d v).dot x = d * v.dot x := by
  simp only [scale, Quad.dot, Nat.mul_add, Nat.mul_assoc]

private theorem dot_diff {x A : Quad} (m : Quad) (hx : x.LE A) :
    m.dot x + m.dot (diff A x) = m.dot A := by
  have he : plus x (diff A x) = A := by
    simp only [plus, diff, Nat.add_sub_of_le hx.1, Nat.add_sub_of_le hx.2.1,
      Nat.add_sub_of_le hx.2.2.1, Nat.add_sub_of_le hx.2.2.2]
  rw [dot_comm m x, dot_comm m (diff A x), ← plus_dot, he, dot_comm]

structure Row where
  w : Quad
  cap : Quad
  C : ℕ

namespace Row

def value (q : Row) (x : Quad) : ℕ :=
  min (q.w.a * x.a) q.cap.a + min (q.w.b * x.b) q.cap.b +
  min (q.w.c * x.c) q.cap.c + min (q.w.d * x.d) q.cap.d

def holds (q : Row) (x : Quad) : Prop := q.value x < q.C

/-- Strict integer inequality allows one unit of gain even at equality at the corner. -/
def excess (q : Row) (A : Quad) : ℕ := q.value A - (q.C - 1)

private theorem single (w c a x : ℕ) : min (w * a) c ≤ min (w * x) c + w * (a - x) := by
  rw [Nat.mul_sub]
  omega

theorem value_le (q : Row) (A x : Quad) :
    q.value A ≤ q.value x + q.w.dot (diff A x) := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (single q.w.a q.cap.a A.a x.a) (single q.w.b q.cap.b A.b x.b))
    (single q.w.c q.cap.c A.c x.c)) (single q.w.d q.cap.d A.d x.d)
  simpa only [value, Quad.dot, diff, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem excess_le (q : Row) (A : Quad) {x : Quad} (h : q.holds x) :
    q.excess A ≤ q.w.dot (diff A x) := by
  have hv := q.value_le A x
  unfold holds at h
  unfold excess
  omega

theorem drop (q : Row) {A x : Quad} {r : ℕ} (h : q.holds x) (hr : r ≤ q.excess A) :
    r ≤ q.w.dot (diff A x) := hr.trans (q.excess_le A h)

end Row

/-- A natural multiplier and the row it multiplies. Repeated rows are allowed. -/
abbrev Term := ℕ × Row

def mass : List Term → Quad
  | [] => ⟨0, 0, 0, 0⟩
  | t :: ts => plus (scale t.1 t.2.w) (mass ts)

def gain (A : Quad) : List Term → ℕ
  | [] => 0
  | t :: ts => t.1 * t.2.excess A + gain A ts

theorem gain_le (A : Quad) {x : Quad} {ts : List Term} (hs : ∀ t ∈ ts, t.2.holds x) :
    gain A ts ≤ (mass ts).dot (diff A x) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [List.forall_mem_cons] at hs
    rw [gain, mass, plus_dot, scale_dot]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (t.2.excess_le A hs.1)) (ih hs.2)

theorem combine {A x m : Quad} {d : ℕ} {ts : List Term} (hx : x.LE A)
    (hs : ∀ t ∈ ts, t.2.holds x) (hm : (mass ts).LE (scale d m)) :
    d * m.dot x + gain A ts ≤ d * m.dot A := by
  have h := Quad.dot_mono (diff A x) hm
  rw [dot_comm (diff A x) (mass ts), dot_comm (diff A x) (scale d m), scale_dot] at h
  calc
    _ ≤ d * m.dot x + d * m.dot (diff A x) := Nat.add_le_add_left ((gain_le A hs).trans h) _
    _ = _ := by rw [← Nat.mul_add, dot_diff m hx]

/-- All numerical conditions are checked by natural arithmetic without division. -/
def check (A m : Quad) (L d : ℕ) (ts : List Term) : Bool :=
  decide ((mass ts).LE (scale d m) ∧ d * m.dot A < d * L + gain A ts)

theorem check_sound {A x m : Quad} {L d : ℕ} {ts : List Term} (hx : x.LE A)
    (hs : ∀ t ∈ ts, t.2.holds x) (h : check A m L d ts = true) : m.dot x < L := by
  simp only [check, decide_eq_true_eq] at h
  apply lt_of_not_ge
  intro hL
  exact (not_le_of_gt h.2) ((Nat.add_le_add (Nat.mul_le_mul_left d hL) le_rfl).trans
    (combine hx hs h.1))

end Erdos699.Peaks.Nine.Combine
