module

public import Erdos699.EightFourLocalHankel
import Mathlib.Tactic.Ring

/-!
# A single translated cluster for a fixed Hankel minor

If the translated moments gain one unit of valuation per degree, their
determinants gain k(k-1) units. Both index sets may have gaps. Expanding
the ordinary powers in the translated basis preserves every lower bound
because the translation is integral.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Polynomial Finset FourPoint FourPoint.Local

set_option maxHeartbeats 1800000
set_option Elab.async false

variable {p k : ℕ}

private theorem shifted_rows (W : ℚ[X] →ₗ[ℚ] ℚ) (c : ℤ) (V : Fin k → ℚ[X]) (d i : ℕ) :
    (fun j => W (X^d * (X-C (c:ℚ))^i * V j)) ∈
      Submodule.span ℤ (Set.range fun (a : ℕ) j => W ((X-C (c:ℚ))^a * V j)) := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Submodule.subset_span (Set.mem_range_self i)
  | succ d ih =>
    have he : (fun j => W (X^(d+1) * (X-C (c:ℚ))^i * V j)) =
        (fun j => W (X^d * (X-C (c:ℚ))^(i+1) * V j)) +
          c • (fun j => W (X^d * (X-C (c:ℚ))^i * V j)) := by
      funext j
      change W (X^(d+1) * (X-C (c:ℚ))^i * V j) =
        W (X^d * (X-C (c:ℚ))^(i+1) * V j) + c • W (X^d * (X-C (c:ℚ))^i * V j)
      rw [← Int.cast_smul_eq_zsmul ℚ, ← map_smul, ← map_add, smul_eq_C_mul]
      apply congrArg W
      ring
    rw [he]
    exact Submodule.add_mem _ (ih (i+1)) (Submodule.smul_mem _ c (ih i))

private theorem sum_weights (s : ℤ) (k : ℕ) :
    ∑ j ∈ range k, (1-s+2*(j:ℤ)) = (k:ℤ)*((k:ℤ)-s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem translated_det [Fact p.Prime] (W : ℚ[X] →ₗ[ℚ] ℚ) (c s : ℤ)
    (h : ∀ j : ℕ, Bound p (1-s+j) (W ((X-C (c:ℚ))^j))) (a b : Fin k → ℕ) :
    Bound p ((k:ℤ)*((k:ℤ)-s)) (Matrix.of fun i j => W (X^(a i) * X^(b j))).det := by
  let Y : ℚ[X] := X-C (c:ℚ)
  let w (i : ℕ) : ℤ := 1-s+2*(i:ℤ)
  have hw : Monotone w := by
    intro i j hij
    unfold w
    omega
  have hval (i j : ℕ) (hne : W (Y^i*Y^j) ≠ 0) :
      w i + w j ≤ 2 * padicValRat p (W (Y^i*Y^j)) := by
    have hv : Bound p (1-s+((i+j:ℕ):ℤ)) (W (Y^i*Y^j)) := by
      rw [← pow_add]
      exact h (i+j)
    have he := hv.resolve_left hne
    unfold w
    omega
  rw [← sum_weights]
  refine det_span _ (fun u j => W (Y^u * X^(b j))) ?_ ?_
  · intro i
    change (fun j => W (X^(a i) * X^(b j))) ∈ _
    simpa only [pow_zero, mul_one] using
      shifted_rows W c (fun j => X^(b j)) (a i) 0
  · intro u
    rw [← Matrix.det_transpose]
    refine det_span _ (fun v i => W (Y^v * Y^(u i))) ?_ ?_
    · intro j
      have he : (fun i => W (X^(b j) * Y^0 * Y^(u i))) =
          (Matrix.of fun i j => W (Y^(u i) * X^(b j))).transpose j := by
        funext i
        rw [pow_zero, mul_one, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
      rw [← he]
      exact shifted_rows W c (fun i => Y^(u i)) (b j) 0
    · intro v
      exact det_labels hw (fun i j => W (Y^i*Y^j)) hval v u

theorem translated_hankel [Fact p.Prime] (D P : ℚ[X]) (c s : ℤ)
    (h : ∀ j : ℕ, Bound p (1-s+j) (atInfinity D P ((X-C (c:ℚ))^j)))
    (col : Fin k ↪ Fin (k+2)) :
    Bound p ((k:ℤ)*((k:ℤ)-s)) ((hankel D P k).submatrix id col).det := by
  have he : (Matrix.of fun i j : Fin k => atInfinity D P (X^i.val * X^(col j).val)) =
      (hankel D P k).submatrix id col := by
    ext i j
    rw [Matrix.of_apply, ← pow_add]
    rfl
  rw [← he]
  exact translated_det (atInfinity D P) c s h Fin.val (fun j => (col j).val)

end Erdos699.Peaks.Eight.Hk.Next25
