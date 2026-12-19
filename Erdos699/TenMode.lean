module

public import Erdos699.SlotForms

/-!
# An effective family of common coefficient factors

For the repeated pair of degrees we use an elementary mode bound for
the binomial distribution. Clearing its polynomial factor gives a
uniform numerical certificate above any supplied threshold.
-/

@[expose] public section
namespace Erdos699.Pade.Ten
open Finset

private theorem mode {a w u v : ℕ} (hw : 0 < w) (h : w*u = v*a) :
    (a+w)^(u+v) ≤ (u+v+1) * (a^u * w^v * (u+v).choose u) := by
  let f (k : ℕ) := a^k * w^(u+v-k) * (u+v).choose k
  have step {k : ℕ} (hk : k < u+v) : f (k+1) * ((k+1)*w) = f k * ((u+v-k)*a) := by
    unfold f
    rw [pow_succ, show u+v-k = u+v-(k+1)+1 by omega, pow_succ w]
    calc
      _ = a^k*w^(u+v-(k+1))*a*w*((u+v).choose (k+1)*(k+1)) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq, show u+v-k = u+v-(k+1)+1 by omega]; ring
  have low {k : ℕ} (hk : k ≤ u) : f k ≤ f u := by
    induction hk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (k+1)*w)
      rw [step (by omega)]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ u*w := Nat.mul_le_mul_right _ hk
        _ = v*a := by rw [Nat.mul_comm u, h]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have high {k : ℕ} (hk : u ≤ k) (hk' : k ≤ u+v) : f k ≤ f u := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (k+1)*w)
      rw [step (by omega)]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ v*a := Nat.mul_le_mul_right _ (by omega)
        _ = u*w := by rw [Nat.mul_comm u, h]
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have ht : (a+w)^(u+v) = ∑ k ∈ range (u+v+1), f k := by
    simpa only [Nat.cast_id] using add_pow a w (u+v)
  rw [ht]
  calc
    _ ≤ ∑ _ ∈ range (u+v+1), f u := sum_le_sum fun k hk =>
      (le_total k u).elim low (fun hku => high hku (by have := mem_range.mp hk; omega))
    _ = _ := by simp [f]

private theorem quadratic {k t A B r : ℕ} (ht : 0 < t)
    (h0 : (k*t)^2 * A^t ≤ B^t) (h1 : (t+1)^2 * A ≤ t^2 * B)
    (hr : t ≤ r) : (k*r)^2 * A^r ≤ B^r := by
  induction r, hr using Nat.le_induction with
  | base => exact h0
  | succ r hr ih =>
    have h : (r+1)^2 * A ≤ r^2 * B := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
      calc
        _ = ((r+1)*t)^2 * A := by ring
        _ ≤ ((t+1)*r)^2 * A := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by rw [add_mul, add_mul, one_mul, one_mul, Nat.mul_comm r t]; omega) _)
        _ = r^2 * ((t+1)^2 * A) := by ring
        _ ≤ r^2 * (t^2 * B) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    calc
      _ = (k^2 * A^r) * ((r+1)^2 * A) := by rw [pow_succ A]; ring
      _ ≤ (k^2 * A^r) * (r^2 * B) := Nat.mul_le_mul_left _ h
      _ = ((k*r)^2 * A^r) * B := by ring
      _ ≤ B^r * B := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

def ratio (a w L t : ℕ) : Prop :=
  let A := 4^a * L * (a^a * w^w)
  let B := (a+w)^(a+w)
  0 < a ∧ 0 < w ∧ 0 < t ∧
    ((a+w+1)*t)^2 * A^t ≤ B^t ∧ (t+1)^2 * A ≤ t^2 * B

instance (a w L t : ℕ) : Decidable (ratio a w L t) := by
  unfold ratio
  dsimp only
  infer_instance

theorem ratio_bound {a w L t r : ℕ} (h : ratio a w L t) (hr : t ≤ r) :
    ((2*(a*r)).choose (a*r) * (w*r+1)) * L^r ≤ (a*r+w*r).choose (a*r) := by
  obtain ⟨ha,hw,ht,h0,h1⟩ := h
  have hq := quadratic ht h0 h1 hr
  have hmo := mode (u := a*r) (v := w*r) hw (show w*(a*r) = w*r*a by ring)
  have hc : (2*(a*r)).choose (a*r) ≤ (4^a)^r := by
    apply (Nat.choose_le_two_pow _ _).trans
    rw [← pow_mul, pow_mul 2 2, show (2 : ℕ)^2 = 4 by decide]
  have hu : (w*r+1)*(a*r+w*r+1) ≤ ((a+w+1)*r)^2 := by
    rw [sq, add_mul (a+w) 1 r, add_mul a w r, one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (a*r+w*r+1) * (a^(a*r) * w^(w*r)))
  calc
    _ ≤ (a*r+w*r+1) * (a^(a*r) * w^(w*r)) * (((4^a)^r * (w*r+1)) * L^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    _ = ((w*r+1)*(a*r+w*r+1)) * (4^a * L * (a^a * w^w))^r := by
      rw [mul_pow, mul_pow, mul_pow, pow_mul a, pow_mul w]; ring
    _ ≤ ((a+w+1)*r)^2 * (4^a * L * (a^a * w^w))^r := Nat.mul_le_mul_right _ hu
    _ ≤ ((a+w)^(a+w))^r := hq
    _ = (a+w)^(a*r+w*r) := by rw [← pow_mul, add_mul]
    _ ≤ _ := hmo.trans_eq (by ring)

def boost (x y z L t : ℕ) : Prop :=
  L = 1 ∨ (x = 2*(x/2) ∧ y = z ∧ ratio (x/2) y L t)

instance (x y z L t : ℕ) : Decidable (boost x y z L t) := by unfold boost; infer_instance

theorem common {x y z L r s t : ℕ} (h : boost x y z L t) (hr : t ≤ r)
    (hs : s ≤ 1) (A B D : ℤ) : Slot.common (x*r) (y*r+s) (z*r) (L^r) A B D := by
  rcases h with rfl | ⟨he,rfl,hh⟩
  · exact ⟨1,1,by decide,by simp,by simp,by simp⟩
  let U := x/2*r
  let V := y*r
  rw [show x*r = 2*U by unfold U; rw [← mul_assoc, ← he]]
  refine ⟨(2*U).choose U * (V+1), (U+V).choose U,
    Nat.mul_pos (Nat.choose_pos (by omega)) (by omega), ratio_bound hh hr, ?_, ?_⟩
  · exact Slot.form_dvd (V := V) (by unfold V; omega) (by unfold V; omega) le_rfl
      (by unfold V; omega) B (-D)
  · exact Slot.form_dvd (V := V) le_rfl (by unfold V; omega) (by unfold V; omega)
      (by unfold V; omega) A D

end Erdos699.Pade.Ten
