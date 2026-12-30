module

public import Erdos699.EightPascalRectangle

/-! # Exact factorization along the two axes of a primitive Pascal entry

Remove the shared part of the aligned factors and the product of the
row denominators. The remaining aligned factor divides the primitive
entry, and its exact cofactor divides the two unaligned axis products.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Peaks.Eight Peaks.Eight.Residual Finset
set_option Elab.async false
set_option maxHeartbeats 1800000

def rowProduct (n j k : ℕ) := ∏ t ∈ range k, common n j t

def axisFront (n x a : ℕ) := ∏ s ∈ range a, Aligned.part n x s

def axisRest (n x a : ℕ) := ∏ s ∈ range a, (x-s) / Aligned.part n x s

theorem axis_split (n x a : ℕ) :
    axisFront n x a * axisRest n x a = x.descFactorial a := by
  rw [axisFront, axisRest, ← prod_mul_distrib, Nat.descFactorial_eq_prod_range]
  exact prod_congr rfl fun s _ => Nat.mul_div_cancel' (Aligned.part_dvd n x s)

private theorem reduce {C F X U : ℕ} (hC : 0 < C) (he : C * X = F * U) :
    ∃ R, X = (F / Nat.gcd C F) * R ∧ U = (C / Nat.gcd C F) * R := by
  have hg := Nat.gcd_pos_of_pos_left F hC
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have ht : (C / Nat.gcd C F) * X = (F / Nat.gcd C F) * U := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), he]
  have hd : C / Nat.gcd C F ∣ U := by
    apply hc.dvd_of_dvd_mul_left
    rw [← ht]
    exact dvd_mul_right _ _
  obtain ⟨R,hR⟩ := hd
  refine ⟨R,?_,hR⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hC (Nat.gcd_dvd_left C F)) hg)
  rw [ht,hR,Nat.mul_left_comm]

variable {n i j k a : ℕ} (hij : i ≤ j) (hj : j ≤ n/2)
include hij hj

theorem primitive_formula (hk : k ≤ i) (ha : a ≤ k) :
    rowProduct n j k * prim n i j k a =
      j.descFactorial a * (n-j).descFactorial (k-a) := by
  induction k generalizing a with
  | zero =>
    have hx : prim n i j 0 0 = 1 := by
      simpa [Finset.range_one] using prim_gcd hij hj (Nat.zero_le i)
    have : a = 0 := by omega
    simp [this, rowProduct, hx]
  | succ k ih =>
    have hr : rowProduct n j (k+1) = rowProduct n j k * common n j k :=
      prod_range_succ _ _
    rw [hr, Nat.mul_assoc]
    cases a with
    | zero =>
      rw [left_transfer hij hj hk (Nat.zero_le k), Nat.mul_left_comm,
        ih (by omega) (Nat.zero_le k)]
      simp [Nat.descFactorial_succ]
    | succ a =>
      rw [primitive_transfer hij hj hk (by omega : a ≤ k), Nat.mul_left_comm,
        ih (by omega) (by omega : a ≤ k), Nat.descFactorial_succ, Nat.succ_sub_succ_eq_sub,
        Nat.mul_assoc]

theorem reduced_axes (hk : k ≤ i) (ha : a ≤ k) :
    let C := rowProduct n j k
    let F := axisFront n j a * axisFront n (n-j) (k-a)
    ∃ R, prim n i j k a = (F / Nat.gcd C F) * R ∧
      axisRest n j a * axisRest n (n-j) (k-a) = (C / Nat.gcd C F) * R := by
  apply reduce
  · apply prod_pos
    intro t ht
    have := mem_range.mp ht
    exact Nat.pos_of_dvd_of_pos (common_dvd _ _ _) (by omega)
  rw [primitive_formula hij hj hk ha, Nat.mul_mul_mul_comm (axisFront n j a),
    axis_split, axis_split]

end Erdos699.PascalBlock
