module

public import Erdos699.JetGrid
public import Erdos699.JetDegree

/-!
# Simple interpolation on the triangular grid

The three nonnegative integer coordinates `x`, `y`, `7 - x - y` sum to seven.
Their falling factorials give a degree-seven separator for each point. Applying
the interpolation bound to these simple values controls all vanishing orders.
-/

@[expose] public section
noncomputable section
namespace Erdos699.JetCover.Grid

open MvPolynomial

variable {K : Type} [Field K]

private def z (i : Fin 36) : ℕ := 7 - (row i).val

private theorem sum_coords (i : Fin 36) : x i + y i + z i = 7 := by
  rw [← row_eq, z, Nat.add_sub_of_le (Nat.le_of_lt_succ (row i).isLt)]

private def third (K : Type) [Field K] : Plane K := C (7 : K) - (X 0 + X 1)

private theorem eval_third (K : Type) [Field K] (i : Fin 36) :
    eval (points K i) (third K) = (z i : K) := by
  rw [third, map_sub, eval_C, map_add, eval_X, eval_X]
  change (7 : K) - ((x i : K) + (y i : K)) = (z i : K)
  rw [sub_eq_iff_eq_add, add_comm (z i : K), ← Nat.cast_add, ← Nat.cast_add, sum_coords]
  simp

private def falling (F : Plane K) (n : ℕ) : Plane K :=
  ∏ r ∈ Finset.range n, (F - C (r : K))

private theorem falling_degree {F : Plane K} (h : F.totalDegree ≤ 1) (n : ℕ) :
    (falling F n).totalDegree ≤ n := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range n, 1 :=
      Finset.sum_le_sum fun _ _ => (totalDegree_sub_C_le _ _).trans h
    _ = n := by simp

private theorem falling_eval [CharZero K] (p : Fin 2 → K) (F : Plane K)
    (n r : ℕ) (h : eval p F = (r : K)) :
    eval p (falling F n) ≠ 0 ↔ n ≤ r := by
  simp only [falling, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, map_sub,
    eval_C, h, sub_ne_zero, ne_eq, Nat.cast_inj]
  exact ⟨fun he => Nat.le_of_not_gt fun hr => he r hr rfl, fun hn _ ht => (ht.trans_le hn).ne'⟩

private def separator (K : Type) [Field K] (i : Fin 36) : Plane K :=
  falling (X 0) (x i) * falling (X 1) (y i) * falling (third K) (z i)

private theorem separator_degree (K : Type) [Field K] (i : Fin 36) :
    (separator K i).totalDegree ≤ 7 := by
  have ht : (third K).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans (by simp)))
  unfold separator
  refine (totalDegree_mul _ _).trans ?_
  rw [← sum_coords i]
  exact Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add
    (falling_degree (by simp) _) (falling_degree (by simp) _))) (falling_degree ht _)

private theorem separator_eval (K : Type) [Field K] [CharZero K] (i j : Fin 36) :
    eval (points K j) (separator K i) ≠ 0 ↔ i = j := by
  have hx : eval (points K j) (X 0) = (x j : K) := eval_X 0
  have hy : eval (points K j) (X 1) = (y j : K) := eval_X 1
  rw [separator, map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff,
    falling_eval _ _ _ _ hx, falling_eval _ _ _ _ hy, falling_eval _ _ _ _ (eval_third K j)]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have hi := sum_coords i
    have hj := sum_coords j
    have ex : x i = x j := by omega
    have ey : y i = y j := by omega
    apply points_injective K
    simp only [points, ex, ey]
  · rintro rfl
    exact ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩

/-- Any simple values at the 36 points are interpolated in total degree at most seven. -/
theorem simple_interpolation (K : Type) [Field K] [CharZero K] :
    Interpolates (points K) (fun _ => 1) 8 := by
  intro f
  let c (i : Fin 36) := eval (points K i) (f i) / eval (points K i) (separator K i)
  refine ⟨∑ i, C (c i) * separator K i, ?_, ?_⟩
  · apply Nat.lt_succ_of_le
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact separator_degree K i)
  · intro i
    rw [pow_one, pointIdeal, RingHom.mem_ker, map_sub, sub_eq_zero, map_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [map_mul, eval_C]
      exact div_mul_cancel₀ _ ((separator_eval K i i).mpr rfl)
    · intro j _ hji
      have he : eval (points K i) (separator K j) = 0 :=
        not_ne_iff.mp (fun hn => hji ((separator_eval K j i).mp hn))
      rw [map_mul, he, mul_zero]

/-- An unconditional bound on the sum of prescribed orders on this grid. -/
theorem simple_all_degrees (K : Type) [Field K] [CharZero K] (m : Fin 36 → ℕ)
    (f : Plane K) (hf : f ≠ 0) (hm : ∀ i, f ∈ pointIdeal (points K i) ^ m i) :
    (∑ i, m i) ≤ 8 * f.totalDegree := by
  simpa only [one_mul] using
    degree_bound (points K) (fun _ => 1) m 8 (by decide) (simple_interpolation K) f hf hm

end Erdos699.JetCover.Grid
