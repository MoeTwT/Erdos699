module

public import Erdos699.EightFiveAxes
public import Erdos699.EightQuintLineOrder

/-! # Necessity of the eight line tests

On each of the selected lines count the local orders at the four free
abscissae. Add one at either of the prescribed points on the first two
rows whenever that point lies on the line.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1100000

private theorem one_on_line {F : Biv} {x y z : ℤ} {i j : ℕ}
    (h : eval ![x,y] F = 0) (hz : i = j → z = y) :
    ∀ d : Exp2, d 0 + d 1 < (if i = j then 1 else 0) →
      (shiftAt ![x,z] F).coeff d = 0 := by
  intro d hd
  split at hd
  next he =>
    have hzero : d = 0 := by
      ext k
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp only [zero_apply] <;>
        omega
    rw [hzero, hz he, shiftAt_constant]
    exact h
  next => omega

private theorem six_orders {F : Biv} (ha : Prime F) (he : F.totalDegree = 5) (k b : ℤ)
    {a c d e v w : ℕ}
    (h₃ : ∀ z : Exp2, z 0 + z 1 < a → (shiftAt ![3,k*3+b] F).coeff z = 0)
    (h₄ : ∀ z : Exp2, z 0 + z 1 < c → (shiftAt ![4,k*4+b] F).coeff z = 0)
    (h₆ : ∀ z : Exp2, z 0 + z 1 < d → (shiftAt ![6,k*6+b] F).coeff z = 0)
    (h₇ : ∀ z : Exp2, z 0 + z 1 < e → (shiftAt ![7,k*7+b] F).coeff z = 0)
    (h₀ : ∀ z : Exp2, z 0 + z 1 < v → (shiftAt ![0,b] F).coeff z = 0)
    (h₁ : ∀ z : Exp2, z 0 + z 1 < w → (shiftAt ![1,k+b] F).coeff z = 0) :
    a + c + d + e + v + w ≤ 5 := by
  let m : ℕ → ℕ
    | 3 => a
    | 4 => c
    | 6 => d
    | 7 => e
    | 0 => v
    | _ => w
  have hs := line_order_le ha he k b {3,4,6,7,0,1} m (by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [m] using h₃
    · simpa [m] using h₄
    · simpa [m] using h₆
    · simpa [m] using h₇
    · simpa [m] using h₀
    · simpa [m] using h₁)
  simpa [m, sum_insert, add_assoc] using hs

/-- A degree-five prime polynomial with the prescribed orders at the four
rows and the two indicated zeros passes both families of line tests. -/
theorem lineTest_true {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    {u : ℕ} (hu : u ≤ 1) (h0 : eval ![0,0] F = 0) (h1 : eval ![1,(u:ℤ)] F = 0)
    {A B C D : Roots}
    (hA : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < A.labels.count s →
      (shiftAt ![3,(s:ℤ)] F).coeff d = 0)
    (hB : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < B.labels.count s →
      (shiftAt ![4,(s:ℤ)] F).coeff d = 0)
    (hC : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < C.labels.count s →
      (shiftAt ![6,(s:ℤ)] F).coeff d = 0)
    (hD : ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < D.labels.count s →
      (shiftAt ![7,(s:ℤ)] F).coeff d = 0) :
    lineTest A B C D u = true := by
  rw [lineTest, List.all_eq_true]
  intro i hi
  have hi4 := List.mem_range.mp hi
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · refine six_orders ha he 0 (i:ℤ) ?_ ?_ ?_ ?_ (one_on_line h0 ?_) (one_on_line h1 ?_)
    · simpa using hA i
    · simpa using hB i
    · simpa using hC i
    · simpa using hD i
    · omega
    · omega
  · refine six_orders ha he 1 (-(i:ℤ)) ?_ ?_ ?_ ?_ (one_on_line h0 ?_) (one_on_line h1 ?_)
    · rw [show 1 * 3 + -(i:ℤ) = ((3-i:ℕ):ℤ) by omega]
      exact hA _
    · rw [show 1 * 4 + -(i:ℤ) = ((4-i:ℕ):ℤ) by omega]
      exact hB _
    · rw [show 1 * 6 + -(i:ℤ) = ((6-i:ℕ):ℤ) by omega]
      exact hC _
    · rw [show 1 * 7 + -(i:ℤ) = ((7-i:ℕ):ℤ) by omega]
      exact hD _
    · omega
    · omega

end Erdos699.Peaks.Eight.Quint
