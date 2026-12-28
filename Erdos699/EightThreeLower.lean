module

public import Erdos699.EightThreeBudget
import Mathlib.Tactic.Ring

/-!
# Lower bound retaining one factor of the larger row

Compare the powers at both endpoints of the interval n^h ≤ m ≤ n^(h+1).
The endpoint used depends on the sign of the excess exponent of m.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine

set_option maxHeartbeats 3200000

private theorem compare {n m h u v a b : ℕ} (hn : 0 < n) (hl : n^h ≤ m) (hu : m ≤ n^(h+1))
    (he : ∀ j, h ≤ j → j ≤ h+1 → u+j*v ≤ a+j*b) :
    n^u * m^v ≤ n^a * m^b := by
  rcases le_total v b with hb|hb
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
    have hw := he h le_rfl (by omega)
    rw [Nat.mul_add] at hw
    rw [pow_add m, mul_left_comm (n^a), mul_comm (n^u)]
    refine Nat.mul_le_mul_left _ ?_
    refine le_trans ?_ (Nat.mul_le_mul_left (n^a) (Nat.pow_le_pow_left hl t))
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right hn (by omega)
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
    have hw := he (h+1) (by omega) le_rfl
    rw [Nat.mul_add] at hw
    rw [pow_add m, mul_left_comm (n^u), mul_comm (n^a)]
    refine Nat.mul_le_mul_left _ ?_
    refine (Nat.mul_le_mul_left (n^u) (Nat.pow_le_pow_left hu t)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right hn (by omega)

private theorem contribution {n m h d i p q A B C X Y Z : ℕ} (hn : 0 < n)
    (hl : n^h ≤ m) (hu : m ≤ n^(h+1)) (hA : A ≤ X) (hB : B ≤ Y) (hC : C ≤ Z)
    (hw : ∀ j, h ≤ j → j ≤ h+1 →
      1000000*(d-i)+161*h+j*1000000 ≤ (q-i)*A + (p-q)*B + j*C) :
    n^(1000000*(d-i)+161*h) * m^1000000 ≤ n^((q-i)*X+(p-q)*Y) * m^Z := by
  apply compare hn hl hu
  intro j h₁ h₂
  exact (hw j h₁ h₂).trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ hA) (Nat.mul_le_mul_left _ hB)) (Nat.mul_le_mul_left _ hC))

private theorem four_min {a b c d e f g j t : ℕ}
    (h0 : t ≤ a * b * c * d)
    (h1 : t ≤ a * b * c * j)
    (h2 : t ≤ a * b * g * d)
    (h3 : t ≤ a * b * g * j)
    (h4 : t ≤ a * f * c * d)
    (h5 : t ≤ a * f * c * j)
    (h6 : t ≤ a * f * g * d)
    (h7 : t ≤ a * f * g * j)
    (h8 : t ≤ e * b * c * d)
    (h9 : t ≤ e * b * c * j)
    (h10 : t ≤ e * b * g * d)
    (h11 : t ≤ e * b * g * j)
    (h12 : t ≤ e * f * c * d)
    (h13 : t ≤ e * f * c * j)
    (h14 : t ≤ e * f * g * d)
    (h15 : t ≤ e * f * g * j)
    : t ≤ min a e * min b f * min c g * min d j := by
  rcases le_total a e with u | u <;> rcases le_total b f with v | v <;>
    rcases le_total c g with w | w <;> rcases le_total d j with z | z
  · rw [min_eq_left u, min_eq_left v, min_eq_left w,
      min_eq_left z]
    exact h0
  · rw [min_eq_left u, min_eq_left v, min_eq_left w,
      min_eq_right z]
    exact h1
  · rw [min_eq_left u, min_eq_left v, min_eq_right w,
      min_eq_left z]
    exact h2
  · rw [min_eq_left u, min_eq_left v, min_eq_right w,
      min_eq_right z]
    exact h3
  · rw [min_eq_left u, min_eq_right v, min_eq_left w,
      min_eq_left z]
    exact h4
  · rw [min_eq_left u, min_eq_right v, min_eq_left w,
      min_eq_right z]
    exact h5
  · rw [min_eq_left u, min_eq_right v, min_eq_right w,
      min_eq_left z]
    exact h6
  · rw [min_eq_left u, min_eq_right v, min_eq_right w,
      min_eq_right z]
    exact h7
  · rw [min_eq_right u, min_eq_left v, min_eq_left w,
      min_eq_left z]
    exact h8
  · rw [min_eq_right u, min_eq_left v, min_eq_left w,
      min_eq_right z]
    exact h9
  · rw [min_eq_right u, min_eq_left v, min_eq_right w,
      min_eq_left z]
    exact h10
  · rw [min_eq_right u, min_eq_left v, min_eq_right w,
      min_eq_right z]
    exact h11
  · rw [min_eq_right u, min_eq_right v, min_eq_left w,
      min_eq_left z]
    exact h12
  · rw [min_eq_right u, min_eq_right v, min_eq_left w,
      min_eq_right z]
    exact h13
  · rw [min_eq_right u, min_eq_right v, min_eq_right w,
      min_eq_left z]
    exact h14
  · rw [min_eq_right u, min_eq_right v, min_eq_right w,
      min_eq_right z]
    exact h15

theorem lower {n m h i p q d : ℕ} {x y : Quad}
    (hn : 0 < n) (hl : n^h ≤ m) (hu : m ≤ n^(h+1)) (hs : Schedule h p q d)
    (hi : i < h/125+3) (hx : ThreeBounds x) (hy : ThreeBounds y) :
    n^(1000000*(d-i)+161*h) * m^1000000 ≤
    min (n^((p-i)*x.a)) (m^y.a) * min (n^((p-i)*x.b)) (m^y.b) *
    min (n^((q-i)*x.c)) (m^y.c) * min (n^((q-i)*x.d)) (m^y.d) := by
  have he : p-i = q-i + (p-q) := by have := hs.bounds; omega
  obtain ⟨x1,x2,x4,x8,x15,x3,x5,x6,x7,x9,x10,x11,x12,x13,x14⟩ := hx
  obtain ⟨y1,y2,y4,y8,y15,y3,y5,y6,y7,y9,y10,y11,y12,y13,y14⟩ := hy
  rw [he]
  apply four_min
  · refine (contribution hn hl hu x15 x3 (le_refl 0)
      (fun _ hj hk => budget15 hs hi hj hk)).trans_eq ?_
    simp only [Quad.sum, Nat.mul_add, Nat.add_mul, pow_add, pow_zero, mul_one]
    ring
  · refine (contribution hn hl hu x7 x3 y8
      (fun _ hj hk => budget7 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x11 x3 y4
      (fun _ hj hk => budget11 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x3 x3 y12
      (fun _ hj hk => budget3 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x13 x1 y2
      (fun _ hj hk => budget13 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x5 x1 y10
      (fun _ hj hk => budget5 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x9 x1 y6
      (fun _ hj hk => budget9 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x1 x1 y14
      (fun _ hj hk => budget1 hs hi hj hk)).trans_eq ?_
    simp only [Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x14 x2 y1
      (fun _ hj hk => budget14 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x6 x2 y9
      (fun _ hj hk => budget6 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x10 x2 y5
      (fun _ hj hk => budget10 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x2 x2 y13
      (fun _ hj hk => budget2 hs hi hj hk)).trans_eq ?_
    simp only [Nat.add_mul, pow_add]
    ring
  · refine (contribution hn hl hu x12 (le_refl 0) y3
      (fun _ hj hk => budget12 hs hi hj hk)).trans_eq ?_
    simp only [Nat.mul_add, pow_add, mul_zero, pow_zero, mul_one]
    ring
  · refine (contribution hn hl hu x4 (le_refl 0) y11
      (fun _ hj hk => budget4 hs hi hj hk)).trans_eq ?_
    simp only [pow_add, mul_zero, pow_zero, mul_one]
    ring
  · refine (contribution hn hl hu x8 (le_refl 0) y7
      (fun _ hj hk => budget8 hs hi hj hk)).trans_eq ?_
    simp only [pow_add, mul_zero, pow_zero, mul_one]
    ring
  · refine (contribution hn hl hu (le_refl 0) (le_refl 0) y15
      (fun _ hj hk => budget0 hs hi hj hk)).trans_eq ?_
    simp only [Quad.sum, pow_add, mul_zero, pow_zero, mul_one, one_mul]

end Erdos699.Peaks.Eight.ShortSpan.Three
