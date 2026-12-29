module

public import Erdos699.EightHighRows
public import Erdos699.EightHighOccupied
import all Erdos699.EightMoreFastProof
import Mathlib.Tactic.ClearExcept

/-! # A moment-indexed check of a free support pattern

Choosing the first two free rows determines the first moments of the
last two. Row six also fixes the second moment of row seven. The available
excess decreases at each step.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine
set_option Elab.async false
set_option maxHeartbeats 2200000

def fit2 (d r : ℕ) (A B : Row) :=
  decide (A.a+B.a+r ≤ d) && decide (A.d+B.e+r ≤ d) &&
  decide (A.b+B.b ≤ d) && decide (A.c+B.d ≤ d) &&
  decide (A.c+B.c ≤ d) && decide (A.b+B.c ≤ d) &&
  decide (A.d+B.d ≤ d) && decide (A.a+B.b ≤ d)

def fit3 (d r : ℕ) (A B C : Row) :=
  decide (A.a+B.a+C.a+r ≤ d) && decide (A.d+B.e+C.g+r ≤ d) &&
  decide (A.b+B.b+C.b ≤ d) && decide (A.c+B.d+C.f ≤ d) &&
  decide (A.c+B.c+C.c ≤ d) && decide (A.b+B.c+C.e ≤ d) &&
  decide (A.d+B.d+C.d ≤ d) && decide (A.a+B.b+C.d ≤ d)

def fit4 (d r : ℕ) (A B C D : Row) :=
  decide (A.a+B.a+C.a+D.a+r ≤ d) && decide (A.d+B.e+C.g+D.h+r ≤ d) &&
  decide (A.b+B.b+C.b+D.b ≤ d) && decide (A.c+B.d+C.f+D.g ≤ d) &&
  decide (A.c+B.c+C.c+D.c ≤ d) && decide (A.b+B.c+C.e+D.f ≤ d) &&
  decide (A.d+B.d+C.d+D.d ≤ d) && decide (A.a+B.b+C.d+D.e ≤ d)

def takeRows (f : ℕ → List Row) (k : ℕ) : ℕ → List Row
  | 0 => f k
  | s+1 => f (200000*(s+1)+k) ++ takeRows f k s

def testD (d : ℕ) (v : Quad) (A B C D : Row) :=
  !(fit4 d v.c A B C D) || checkOcc d v A B C D

def testC (d : ℕ) (v : Quad) (seven : ℕ → List Row) (A B : Row) (s : ℕ) (C : Row) :=
  !(fit3 d v.c A B C) ||
    (takeRows seven (1024*(4*B.first-3*A.first)+(A.second+2*C.second-2*B.second))
      (s-weight d C)).all (testD d v A B C)

def testB (d : ℕ) (v : Quad) (six seven : ℕ → List Row) (A : Row) (s : ℕ) (B : Row) :=
  !(fit2 d v.c A B) ||
    (takeRows six (3*B.first-2*A.first) (s-weight d B)).all
      (testC d v seven A B (s-weight d B))

def testA (d : ℕ) (v : Quad) (z : Shape) (six seven : ℕ → List Row) (A : Row) :=
  (rowList d 4 z.b (z.slack-weight d A)).all (testB d v six seven A (z.slack-weight d A))

def scan (d : ℕ) (v : Quad) (z : Shape) (six seven : ℕ → List Row) :=
  (rowList d 3 4 z.slack).all (testA d v z six seven)

private theorem included {f : ℕ → List Row} {r : Row} {k u s : ℕ}
    (h : r ∈ f (200000*u+k)) (hu : u ≤ s) : r ∈ takeRows f k s := by
  induction s with
  | zero =>
    rw [takeRows]
    simpa only [show u = 0 by omega,mul_zero,zero_add] using h
  | succ s ih =>
    rw [takeRows,List.mem_append]
    by_cases he : u = s+1
    · exact Or.inl (he ▸ h)
    exact Or.inr (ih (by omega))

theorem fitting {d : ℕ} {v : Quad} {w : Grid} (h : Config d v w) :
    fit2 d v.c w.r3 w.r4 = true ∧ fit3 d v.c w.r3 w.r4 w.r6 = true ∧
      fit4 d v.c w.r3 w.r4 w.r6 w.r7 = true := by
  have hs := shape0 (r:=w.r0) (h.shape 0 (by decide))
  have hc : v.c ≤ w.r0.a := ((h.rows 0 (by decide)).symm.trans (congrArg Row.total hs.symm)).le
  have hf := Grid.free_bounds h.pass _ hc
  have a := hf.1 0 (by decide)
  have b := hf.1 1 (by decide)
  have c := hf.1 2 (by decide)
  have u := hf.1 3 (by decide)
  have e := hf.2 0 (by decide)
  have f := hf.2 1 (by decide)
  have g := hf.2 2 (by decide)
  have j := hf.2 3 (by decide)
  simp [Row.get] at a b c u e f g j
  simp only [fit2,fit3,fit4,Bool.and_eq_true,decide_eq_true_eq]
  clear * - a b c u e f g j
  omega

def Excluded (d : ℕ) (v : Quad) (z : Shape) : Prop :=
  ∀ w : Grid, Config d v w → InShape d w z → False

theorem reject {d i j : ℕ} {v : Quad} {z : Shape} {six seven : ℕ → List Row}
    (hi : z.slack ≤ i) (hj : z.slack ≤ j)
    (h6 : ∀ {r}, OnRow d 6 z.c i r → r ∈ six (200000*weight d r+r.first))
    (h7 : ∀ {r}, OnRow d 7 z.e j r →
      r ∈ seven (200000*weight d r+(1024*r.first+r.second)))
    (hs : scan d v z six seven = true) : Excluded d v z := by
  intro w h hz
  obtain ⟨fa,fb,fc⟩ := fitting h
  have hu : weight d w.r3 + weight d w.r4 + weight d w.r6 + weight d w.r7 ≤ z.slack := hz.slack
  have ha : OnRow d 3 4 z.slack w.r3 :=
    ⟨h.rows 3 (by decide),h.shape 3 (by decide),hz.a,by clear * - hu;omega⟩
  have hb : OnRow d 4 z.b (z.slack-weight d w.r3) w.r4 :=
    ⟨h.rows 4 (by decide),h.shape 4 (by decide),hz.b,by clear * - hu;omega⟩
  have hc : OnRow d 6 z.c i w.r6 :=
    ⟨h.rows 6 (by decide),h.shape 6 (by decide),hz.c,by clear * - hu hi;omega⟩
  have he : OnRow d 7 z.e j w.r7 :=
    ⟨h.rows 7 (by decide),h.shape 7 (by decide),hz.e,by clear * - hu hj;omega⟩
  have hm := h.moments
  have k6 : 3*w.r4.first-2*w.r3.first = w.r6.first := by clear * - hm;omega
  have k7 : 1024*(4*w.r4.first-3*w.r3.first)+(w.r3.second+2*w.r6.second-2*w.r4.second) =
      1024*w.r7.first+w.r7.second := by clear * - hm;omega
  rw [scan] at hs
  have sa := List.all_eq_true.mp hs _ (mem_row (by decide) ha)
  rw [testA] at sa
  have sb := List.all_eq_true.mp sa _ (mem_row (by decide) hb)
  simp only [testB,fa,Bool.not_true,Bool.false_or,k6] at sb
  have sc := List.all_eq_true.mp sb _ (included (h6 hc) (by clear * - hu;omega))
  simp only [testC,fb,Bool.not_true,Bool.false_or,k7] at sc
  have se := List.all_eq_true.mp sc _ (included (h7 he) (by clear * - hu;omega))
  simp only [testD,fc,Bool.not_true,Bool.false_or] at se
  exact no_occupied h se

end Erdos699.Peaks.Eight.Quint.Geo.High
