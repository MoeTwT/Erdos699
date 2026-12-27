module

public import Erdos699.EightResidualGap

/-!
# Moving interpolation conditions between primes

Work in millionths of a condition. Move surplus weight from places
where the first row is deeper to places where the second row is deeper.
Each unit gained is worth at least 271845. Round the four resulting
orders up only at the end. This costs at most four extra conditions,
one per prime, absorbed by using the exact maximal Taylor index.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Adaptive
open Slots Nine
set_option maxHeartbeats 4000000

private def move (h x y : ℕ) := h * (x-y)

private def order (h x y j : ℕ) :=
  (1000000*h - move h x y + j) / 1000000 + 1

private theorem cap {h x y : ℕ} (hx : x ≤ 1000000) :
    move h x y ≤ 1000000*h := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left h (by omega)

private theorem cost {h x y : ℕ} :
    h*x = h*min x y + move h x y := by
  unfold move
  rw [← Nat.mul_add]
  exact congrArg (h * ·) (by omega)

private theorem gain {h x y j : ℕ} (hx : 271845 ≤ x) (hu : x ≤ 1000000)
    (hj : j ≤ move h y x) :
    1000000*(h*min x y) + 271845*j ≤ 1000000*min (order h x y j*x) (h*y) := by
  have hl : 271845*j ≤ j*x := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left j hx
  have ha : move h x y*x ≤ 1000000*move h x y := by
    rw [Nat.mul_comm 1000000]
    exact Nat.mul_le_mul_left _ hu
  have hb : j*x ≤ 1000000*move h y x := by
    rw [Nat.mul_comm 1000000]
    exact Nat.mul_le_mul hj hu
  have hp := Nat.mul_le_mul_right x (show 1000000*h - move h x y + j ≤
      1000000 * order h x y j by unfold order; omega)
  rw [Nat.add_mul, Nat.sub_mul, Nat.mul_assoc 1000000, Nat.mul_assoc 1000000] at hp
  have h₁ := cost (h:=h) (x:=x) (y:=y)
  have h₂ := cost (h:=h) (x:=y) (y:=x)
  rw [min_comm] at h₂
  omega

private theorem parts {a b c d z : ℕ} (hz : z ≤ a+b+c+d) :
    ∃ i j k l : ℕ, i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ l ≤ d ∧ i+j+k+l = z := by
  exact ⟨min a z, min b (z-a), min c (z-a-b), z-a-b-c, by omega⟩

private def available (h : ℕ) (x y : Quad) :=
  move h x.a y.a + move h x.b y.b + move h x.c y.c + move h x.d y.d

private def common (x y : Quad) :=
  min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d

private theorem total {x y : Quad} (hx : Residual.ranges x) (h : ℕ) :
    2590000*h ≤ h*common x y + available h x y := by
  have hs : 2590000 ≤ x.a + x.b + x.c + x.d := by
    simp only [Residual.ranges, Quad.LE] at hx
    omega
  have ht := Nat.mul_le_mul_left h hs
  rw [Nat.mul_comm h 2590000, Nat.mul_add, Nat.mul_add, Nat.mul_add] at ht
  have h₁ := cost (h:=h) (x:=x.a) (y:=y.a)
  have h₂ := cost (h:=h) (x:=x.b) (y:=y.b)
  have h₃ := cost (h:=h) (x:=x.c) (y:=y.c)
  have h₄ := cost (h:=h) (x:=x.d) (y:=y.d)
  simp only [common, available, Nat.mul_add]
  omega

private theorem allocate {x y : Quad} (hx : Residual.ranges x) {h goal : ℕ}
    (hv : 1000000*(goal*h) ≤ 1000000*(h*common x y) + 271845*min (available h x y) (available h y x)) :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+4 ∧
      goal*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) := by
  have hh' := min_le_left (available h x y) (available h y x)
  obtain ⟨i,j,k,l,hi,hj,hk,hl,hij⟩ := parts
    (a:=move h y.a x.a) (b:=move h y.b x.b) (c:=move h y.c x.c) (d:=move h y.d x.d)
    (min_le_right (available h x y) (available h y x))
  simp only [Residual.ranges, Quad.LE] at hx
  have ha : x.a ≤ 1000000 := by omega
  have hb : x.b ≤ 1000000 := by omega
  have hc : x.c ≤ 1000000 := by omega
  have hd : x.d ≤ 1000000 := by omega
  let K (p : ℕ) := if p = 2 then order h x.a y.a i else
    if p = 3 then order h x.b y.b j else
    if p = 5 then order h x.c y.c k else order h x.d y.d l
  refine ⟨K,?_,?_⟩
  · have ha' := cap (h:=h) (y:=y.a) ha
    have hb' := cap (h:=h) (y:=y.b) hb
    have hc' := cap (h:=h) (y:=y.c) hc
    have hd' := cap (h:=h) (y:=y.d) hd
    unfold available at hh' hij
    simp only [K, order, show (3:ℕ) ≠ 2 by decide, show (5:ℕ) ≠ 2 by decide,
      show (5:ℕ) ≠ 3 by decide, show (7:ℕ) ≠ 2 by decide, show (7:ℕ) ≠ 3 by decide,
      show (7:ℕ) ≠ 5 by decide, ite_false, ite_true]
    omega
  · rw [← hij] at hv
    simp only [common, Nat.mul_add] at hv
    have hh := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (gain (by omega) ha hi) (gain (by omega) hb hj)) (gain (by omega) hc hk))
      (gain (by omega) hd hl)
    change goal*h ≤ min (order h x.a y.a i*x.a) (h*y.a) +
      min (order h x.b y.b j*x.b) (h*y.b) + min (order h x.c y.c k*x.c) (h*y.c) +
      min (order h x.d y.d l*x.d) (h*y.d)
    omega

private theorem value {x y : Quad} (hx : Residual.ranges x) (hy : Residual.ranges y)
    (ho : 2266000 ≤ common x y) {h : ℕ} :
    1000000*(2354000*h) ≤ 1000000*(h*common x y) + 271845*min (available h x y) (available h y x) := by
  have hx' := total (y:=y) hx h
  have hy' := total (y:=x) hy h
  rw [show common y x = common x y by simp only [common, min_comm]] at hy'
  have ht := Nat.mul_le_mul_left h ho
  rw [Nat.mul_comm h 2266000] at ht
  omega

theorem budget {x y : Quad} (hx : Residual.ranges x) (hy : Residual.ranges y)
    (ho : 2266000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d)
    {h : ℕ} :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+4 ∧
      2354000*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) :=
  allocate hx (value (h:=h) hx hy ho)

private theorem valueFive {x y : Quad} (hx : Residual.ranges x) (hy : Residual.ranges y)
    (ho : 2302000 ≤ common x y) {h : ℕ} :
    1000000*(2380000*h) ≤ 1000000*(h*common x y) + 271845*min (available h x y) (available h y x) := by
  have hx' := total (y:=y) hx h
  have hy' := total (y:=x) hy h
  rw [show common y x = common x y by simp only [common, min_comm]] at hy'
  have ht := Nat.mul_le_mul_left h ho
  rw [Nat.mul_comm h 2302000] at ht
  omega

theorem budgetFive {x y : Quad} (hx : Residual.ranges x) (hy : Residual.ranges y)
    (ho : 2302000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d)
    {h : ℕ} :
    ∃ K : ℕ → ℕ, K 2 + K 3 + K 5 + K 7 ≤ 4*h+4 ∧
      2380000*h ≤ min (K 2*x.a) (h*y.a) + min (K 3*x.b) (h*y.b) +
        min (K 5*x.c) (h*y.c) + min (K 7*x.d) (h*y.d) :=
  allocate hx (valueFive (h:=h) hx hy ho)

end Erdos699.Peaks.Eight.Adaptive
