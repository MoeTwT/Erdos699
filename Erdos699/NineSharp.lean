module

public import Erdos699.NineCombine
import Mathlib.Tactic.Ring

/-!
# A weighted decrease for capped rows

At an upper corner a coordinate may already exceed its cap. In that
case its first decrease only removes the excess over the cap. Counting
this distance gives a stronger test even when only one row is used.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Combine.Row

set_option maxHeartbeats 2000000

private theorem part {x a w c m b e : ℕ} (_hx : x ≤ a)
    (h : w*b ≤ m*(e + (w*a-c))) :
    b * min e (min (w*a) c - min (w*x) c) ≤ e * (m * (a-x)) := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hc : c ≤ w*x
  · have hzero : min (w*a) c - min (w*x) c = 0 := by omega
    simp [hzero]
  let t := min e (min (w*a) c - min (w*x) c)
  have ht : t ≤ e := min_le_left ..
  have hle : (w*a-c) + t ≤ w*(a-x) := by
    rw [Nat.mul_sub]
    unfold t
    omega
  change b*t ≤ e * (m * (a-x))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hw)
  calc
    w*(b*t) = (w*b)*t := by rw [Nat.mul_assoc]
    _ ≤ (m*(e+(w*a-c)))*t := Nat.mul_le_mul_right _ h
    _ = m*(e*t+(w*a-c)*t) := by rw [Nat.mul_assoc, Nat.add_mul]
    _ ≤ m*(e*t+(w*a-c)*e) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ht))
    _ = (m*e)*((w*a-c)+t) := by ring
    _ ≤ (m*e)*(w*(a-x)) := Nat.mul_le_mul_left _ hle
    _ = w*(e*(m*(a-x))) := by ring

private theorem total (u v w z : ℕ) {f g h j C : ℕ} (hc : f+g+h+j < C) :
    let e := u+v+w+z - (C-1)
    e ≤ min e (u-f) + min e (v-g) + min e (w-h) + min e (z-j) := by
  dsimp only
  omega

/-- With required decrease e, a coordinate with weight w must move
at least (e + (w*a-c))/w to supply the entire decrease on its own.
The check uses integer products and permits zero weights. -/
def sharp (A m : Quad) (L : ℕ) (r : Row) : Bool :=
  let e := r.excess A
  let b := m.dot A + 1 - L
  decide (0 < e ∧
    r.w.a*b ≤ m.a*(e + (r.w.a*A.a-r.cap.a)) ∧
    r.w.b*b ≤ m.b*(e + (r.w.b*A.b-r.cap.b)) ∧
    r.w.c*b ≤ m.c*(e + (r.w.c*A.c-r.cap.c)) ∧
    r.w.d*b ≤ m.d*(e + (r.w.d*A.d-r.cap.d)))

private theorem restore (m : Quad) {x A : Quad} (hx : x.LE A) :
    m.dot x + m.dot (diff A x) = m.dot A := by
  have h (k a y : ℕ) (hy : y ≤ a) : k*y + k*(a-y) = k*a := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hy]
  have ha := h m.a _ _ hx.1
  have hb := h m.b _ _ hx.2.1
  have hc := h m.c _ _ hx.2.2.1
  have hd := h m.d _ _ hx.2.2.2
  simp only [Quad.dot, diff]
  omega

theorem sharp_sound {x A m : Quad} {L : ℕ} {r : Row}
    (hx : x.LE A) (hr : r.holds x) (hs : sharp A m L r = true) : m.dot x < L := by
  simp only [sharp, decide_eq_true_eq] at hs
  obtain ⟨he,ha,hb,hc,hd⟩ := hs
  let e := r.excess A
  let b := m.dot A + 1 - L
  have hp := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (part hx.1 ha) (part hx.2.1 hb)) (part hx.2.2.1 hc)) (part hx.2.2.2 hd)
  unfold holds value at hr
  have ht := total (min (r.w.a*A.a) r.cap.a) (min (r.w.b*A.b) r.cap.b)
    (min (r.w.c*A.c) r.cap.c) (min (r.w.d*A.d) r.cap.d) hr
  have hg : b*e ≤ e*(m.dot (diff A x)) := by
    refine (Nat.mul_le_mul_left b ht).trans ?_
    simpa only [b, e, Quad.dot, diff, Nat.mul_add, excess, value] using hp
  have hdrop : b ≤ m.dot (diff A x) :=
    Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm e b]; exact hg) he
  have hrestore := restore m hx
  unfold b at hdrop
  omega

end Erdos699.Peaks.Nine.Combine.Row
