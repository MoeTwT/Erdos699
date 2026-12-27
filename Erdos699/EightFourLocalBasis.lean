module

public import Erdos699.EightFourLocalDet
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# A polynomial basis adapted to two clusters

Merge the increasing lists a + 2 e i and b + 2 f j, retaining how many
terms came from each list. The polynomials X^i (X − 7)^j at successive
steps form a monic basis over the integers. This allows separate estimates
for the two clusters without expanding any mixed minor.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Finset

set_option maxHeartbeats 1200000

structure Weights where
  a : ℤ
  b : ℤ
  e : ℕ
  f : ℕ

namespace Weights
variable (r : Weights)

def left (u : ℕ) : ℤ := r.a + 2*(r.e:ℤ)*u
def right (v : ℕ) : ℤ := r.b + 2*(r.f:ℤ)*v
def fee (s : ℕ × ℕ) : ℤ := min (r.left s.1) (r.right s.2)
def next (s : ℕ × ℕ) : ℕ × ℕ :=
  if r.left s.1 ≤ r.right s.2 then (s.1+1,s.2) else (s.1,s.2+1)

def walk : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => r.next (walk j)

def weight (i : ℕ) : ℤ := r.fee (r.walk i)

def total (s : ℕ × ℕ) : ℤ :=
  s.1 * r.a + (r.e:ℤ)*s.1*((s.1:ℤ)-1) + s.2*r.b + (r.f:ℤ)*s.2*((s.2:ℤ)-1)

def poly (i : ℕ) : ℚ[X] := X^(r.walk i).1 * (X-C 7)^(r.walk i).2

theorem count (i : ℕ) : (r.walk i).1 + (r.walk i).2 = i := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [walk]
    unfold next
    split <;> simp only <;> omega

theorem monotone : Monotone r.weight := by
  apply monotone_nat_of_le_succ
  intro i
  unfold weight
  rw [walk]
  unfold next
  split <;> simp only [fee, left, right, Nat.cast_add, Nat.cast_one, mul_add, mul_one] <;> omega

theorem total_step (s : ℕ × ℕ) : r.total (r.next s) = r.total s + r.fee s := by
  unfold next fee
  split
  next h =>
    rw [min_eq_left h]
    simp only [total, left, Nat.cast_add, Nat.cast_one]
    ring
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    simp only [total, right, Nat.cast_add, Nat.cast_one]
    ring

theorem accumulated (k : ℕ) : ∑ i ∈ range k, r.weight i = r.total (r.walk k) := by
  induction k with
  | zero => simp [walk, total]
  | succ k ih =>
    rw [sum_range_succ, ih, walk, total_step]
    rfl

theorem poly_zero : r.poly 0 = 1 := by simp [poly, walk]

theorem step_poly (i : ℕ) :
    ∃ c : ℤ, X * r.poly i = r.poly (i+1) + C (c:ℚ) * r.poly i := by
  unfold poly
  rw [walk]
  unfold next
  split
  · refine ⟨0, ?_⟩
    simp only [pow_succ, Int.cast_zero, map_zero]
    ring
  · refine ⟨7, ?_⟩
    simp only [pow_succ, Int.cast_ofNat]
    ring

variable {k p : ℕ} (W : ℚ[X] →ₗ[ℚ] ℚ)

theorem rows (V : Fin k → ℚ[X]) (d i : ℕ) :
    (fun j => W (X^d * r.poly i * V j)) ∈
      Submodule.span ℤ (Set.range fun a j => W (r.poly a * V j)) := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Submodule.subset_span (Set.mem_range_self i)
  | succ d ih =>
    obtain ⟨c,hc⟩ := r.step_poly i
    have he : (fun j => W (X^(d+1) * r.poly i * V j)) =
        (fun j => W (X^d * r.poly (i+1) * V j)) + c • (fun j => W (X^d * r.poly i * V j)) := by
      funext j
      change W (X^(d+1) * r.poly i * V j) =
        W (X^d * r.poly (i+1) * V j) + c • W (X^d * r.poly i * V j)
      rw [← Int.cast_smul_eq_zsmul ℚ, ← map_smul, ← map_add, smul_eq_C_mul]
      apply congrArg W
      rw [pow_succ, mul_assoc (X^d) X, hc]
      ring
    rw [he]
    exact Submodule.add_mem _ (ih (i+1)) (Submodule.smul_mem _ c (ih i))

def entry (u v : ℕ) : ℤ := min (r.a + (r.e:ℤ)*u) (r.b + (r.f:ℤ)*v)

theorem pair_weight {W : ℚ[X] →ₗ[ℚ] ℚ}
    (h : ∀ u v : ℕ, Bound p (r.entry u v) (W (X^u * (X-C 7)^v))) (i j : ℕ)
    (hne : W (r.poly i * r.poly j) ≠ 0) :
    r.weight i + r.weight j ≤ 2*padicValRat p (W (r.poly i * r.poly j)) := by
  have hq : Bound p (r.entry ((r.walk i).1 + (r.walk j).1) ((r.walk i).2 + (r.walk j).2))
      (W (r.poly i * r.poly j)) := by
    unfold poly
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact h _ _
  have hv := hq.resolve_left hne
  simp only [weight, fee, left, right, entry, Nat.cast_add, mul_add, mul_assoc] at hv ⊢
  omega

theorem determinant [Fact p.Prime] {W : ℚ[X] →ₗ[ℚ] ℚ}
    (h : ∀ u v : ℕ, Bound p (r.entry u v) (W (X^u * (X-C 7)^v)))
    (x y : Fin k → ℕ) :
    Bound p (r.total (r.walk k)) (Matrix.of fun i j => W (X^(x i) * X^(y j))).det := by
  rw [← r.accumulated]
  refine det_span _ (fun a j => W (r.poly a * X^(y j))) ?_ ?_
  · intro i
    change (fun j => W (X^(x i) * X^(y j))) ∈ _
    simpa only [r.poly_zero, mul_one] using
      r.rows W (fun j => X^(y j)) (x i) 0
  · intro a
    rw [← Matrix.det_transpose]
    refine det_span _ (fun b i => W (r.poly b * r.poly (a i))) ?_ ?_
    · intro j
      have he : (fun i => W (X^(y j) * r.poly 0 * r.poly (a i))) =
          (Matrix.of fun i j => W (r.poly (a i) * X^(y j))).transpose j := by
        funext i
        rw [r.poly_zero, mul_one, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
      rw [← he]
      exact r.rows W (fun i => r.poly (a i)) (y j) 0
    · intro b
      exact det_labels r.monotone (fun i j => W (r.poly i * r.poly j)) (r.pair_weight h) b a

end Weights

/-- A bound for any fixed nonzero Hankel minor, with arbitrary row and column indices. -/
theorem local_minor {p k : ℕ} [Fact p.Prime] {a b : ℤ} {e f : ℕ}
    (W : ℚ[X] →ₗ[ℚ] ℚ)
    (h : ∀ u v : ℕ, Bound p (min (a + (e:ℤ)*u) (b + (f:ℤ)*v)) (W (X^u * (X-C 7)^v)))
    (x y : Fin k → ℕ)
    (hn : (Matrix.of fun i j => W (X^(x i) * X^(y j))).det ≠ 0) :
    ∃ u v : ℕ, u+v=k ∧ (u:ℤ)*a + (e:ℤ)*u*((u:ℤ)-1) + (v:ℤ)*b + (f:ℤ)*v*((v:ℤ)-1) ≤
      padicValRat p (Matrix.of fun i j => W (X^(x i) * X^(y j))).det := by
  let r : Weights := ⟨a,b,e,f⟩
  exact ⟨(r.walk k).1, (r.walk k).2, r.count k, (r.determinant h x y).resolve_left hn⟩

end Erdos699.Peaks.Eight.FourPoint.Local
