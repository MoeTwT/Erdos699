module

public import Erdos699.EightWideLineGrid

/-! # Reflecting multiplicities across the middle of each row -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

def front (A : Row) : Bool := decide (A.a < A.d ∨ (A.a = A.d ∧ A.b ≤ A.c))

def Row.rev (r : Row) (t : ℕ) : Row :=
  Row.ofFun fun i => if i ≤ t then r.get (t-i) else 0

theorem Row.get_rev (r : Row) {t i : ℕ} (hi : i < 8) :
    (r.rev t).get i = if i ≤ t then r.get (t-i) else 0 := Row.get_ofFun _ hi

def Grid.mirror (w : Grid) : Grid :=
  ⟨w.r0.rev 0,w.r1.rev 1,w.r2.rev 2,w.r3.rev 3,
   w.r4.rev 4,w.r5.rev 5,w.r6.rev 6,w.r7.rev 7⟩

theorem Grid.get_mirror (w : Grid) {t : ℕ} (ht : t < 8) :
    w.mirror.get t = (w.get t).rev t := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Grid.front_mirror {w : Grid} (h : front w.r3 ≠ true) : front w.mirror.r3 = true := by
  simp only [front, ne_eq, decide_eq_true_eq] at h ⊢
  change w.r3.d < w.r3.a ∨ (w.r3.d = w.r3.a ∧ w.r3.c ≤ w.r3.b)
  omega

end Erdos699.Peaks.Eight.Quint.Wide
