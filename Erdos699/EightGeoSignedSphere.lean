module

public import Erdos699.EightSphereQuadratic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact bounds for a triangular system of linear forms

Each step selects the last unassigned integer. The remaining weighted
sum of squares bounds every linear combination of the remaining forms.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 2600000

structure Layer where
  w : ℕ
  a : ℕ
  b : Row

def Layer.atZ (f : Layer) (z : Row) (k : ℤ) : ℤ :=
  f.a*k + dotZ z f.b

def Layer.cost (f : Layer) (z : Row) (k : ℤ) : ℤ :=
  f.w*f.atZ z k*f.atZ z k

def Layer.line (f : Layer) (n : ℕ) : Row :=
  List.replicate n 0 ++ ((f.a:ℤ)::f.b)

theorem dot_pad (a b r : Row) :
    dotZ (a++b) (List.replicate a.length 0 ++ r) = dotZ b r := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    simp only [List.cons_append,List.length_cons,List.replicate_succ,dotZ,zero_mul,zero_add,ih]

theorem line_eval (f : Layer) (a z : Row) (k : ℤ) :
    dotZ (a++k::z) (f.line a.length) = f.atZ z k := by
  rw [Layer.line,dot_pad]; rfl

def ell : List Layer → List QuadTerm
  | [] => []
  | f::l => ((f.w:ℤ),f.line l.length,f.line l.length) :: ell l

def energy (l : List Layer) (x : Row) := squareSum x (ell l)

theorem energy_cons (l : List Layer) (f : Layer) (x : Row) :
    energy (f::l) x = f.w*dotZ x (f.line l.length)*dotZ x (f.line l.length) + energy l x := rfl

theorem energy_nonneg (l : List Layer) (x : Row) : 0 ≤ energy l x := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih =>
    rw [energy_cons,mul_assoc]
    exact add_nonneg (mul_nonneg (by omega) (mul_self_nonneg _)) ih

def linear : List Layer → Row → Row
  | f::l, p::ps => add (mul (f.w*p) (f.line l.length)) (linear l ps)
  | _, _ => []

def size : List Layer → Row → ℤ
  | f::l, p::ps => f.w*p*p + size l ps
  | _, _ => 0

theorem size_nonneg (l : List Layer) (u : Row) : 0 ≤ size l u := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons f l ih =>
    cases u with
    | nil => exact le_rfl
    | cons v u =>
      rw [size,mul_assoc]
      exact add_nonneg (mul_nonneg (by omega) (mul_self_nonneg _)) (ih u)

theorem dotZ_empty (x : Row) : dotZ x [] = 0 := by cases x <;> rfl

theorem aux_bound (l : List Layer) (x u : Row) (a b : ℤ) :
    0 ≤ a^2*energy l x - 2*a*b*dotZ x (linear l u) + b^2*size l u := by
  induction l generalizing u with
  | nil => simp [linear,size,dotZ_empty,energy,ell,squareSum]
  | cons f l ih =>
    cases u with
    | nil =>
      simp only [size,linear,dotZ_empty,mul_zero,sub_zero,add_zero]
      exact mul_nonneg (sq_nonneg a) (energy_nonneg _ _)
    | cons v u =>
      rw [energy_cons,size,linear,dotZ_add,dotZ_mul]
      have hr := mul_nonneg (show (0:ℤ) ≤ f.w by omega)
        (sq_nonneg (a*dotZ x (f.line l.length) - b*v))
      linarith only [ih u,hr]

structure Barrier where
  c : ℤ
  u : Row

def Barrier.holds (g : Barrier) (l : List Layer) (x : Row) : Prop :=
  0 ≤ g.c + dotZ x (linear l g.u)

def Barrier.closed (g : Barrier) (l : List Layer) (b : ℤ) :=
  decide (g.c < 0 ∧ b * size l g.u < g.c^2)

def Barrier.next (g : Barrier) (w : ℕ) (z : ℤ) : Barrier :=
  match g.u with
  | [] => g
  | v::u => ⟨g.c + w*v*z,u⟩

theorem Barrier.step {g : Barrier} {l : List Layer} {x : Row} {f : Layer}
    (h : g.holds (f::l) x) :
    (g.next f.w (dotZ x (f.line l.length))).holds l x := by
  rcases g with ⟨c,_|⟨v,u⟩⟩
  · simpa [holds,next,linear,dotZ_empty,show linear l [] = [] by cases l <;> rfl] using h
  · simpa only [holds,next,linear,dotZ_add,dotZ_mul,add_assoc] using h

theorem Barrier.absurd {g : Barrier} {l : List Layer} {b : ℤ} {x : Row}
    (h : g.holds l x) (hc : g.closed l b = true) (he : energy l x ≤ b) : False := by
  obtain ⟨hn,hq⟩ := of_decide_eq_true hc
  unfold holds at h
  have hn' := size_nonneg l g.u
  rcases hn'.eq_or_lt with h0|hp
  · have ha := aux_bound l x g.u 1 (b+1)
    rw [← h0] at ha
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ dotZ x (linear l g.u) by omega)
      (show 0 ≤ b+1 by have := energy_nonneg l x; omega)
    linarith only [energy_nonneg l x,he,ha,hm]
  · have ha := aux_bound l x g.u (size l g.u) (-g.c)
    have hm := mul_le_mul_of_nonneg_left (show -g.c ≤ dotZ x (linear l g.u) by omega)
      (mul_nonneg hn' (show 0 ≤ -g.c by omega))
    have hw := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right he hn').trans_lt hq) hp
    linarith only [hm,hw,ha]

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
