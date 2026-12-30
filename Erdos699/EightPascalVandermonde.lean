module

public import Erdos699.EightPascalTransfer
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Arbitrary minors of the primitive Pascal block

Choose any list of positions on one row, then follow their right
descendants. Scaling each column by the product of the transfer
coefficients identifies the determinant with a Vandermonde product
in the chosen positions, times the starting entries.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Peaks.Eight.Residual Finset Matrix
set_option Elab.async false
set_option maxHeartbeats 2300000

def transferProd (n j k d : ℕ) : ℕ := ∏ t ∈ range d, common n j (k+t)

def staircase (n i j k : ℕ) {r : ℕ} (a : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun b d => (prim n i j (k+d.val) (a b+d.val) : ℤ)

variable {n i j k d x r : ℕ} (hij : i ≤ j) (hj : j ≤ n/2)
include hij hj

theorem iter_transfer (hk : k+d ≤ i) (hx : x ≤ k) :
    transferProd n j k d * prim n i j (k+d) (x+d) =
    (j-x).descFactorial d * prim n i j k x := by
  induction d with
  | zero => simp [transferProd]
  | succ d ih =>
    have ht : k+d < i := by omega
    rw [show transferProd n j k (d+1) = transferProd n j k d * common n j (k+d)
      by exact prod_range_succ _ _, ← Nat.add_assoc k d 1, ← Nat.add_assoc x d 1,
      Nat.mul_assoc, primitive_transfer hij hj ht (by omega : x+d ≤ k+d),
      Nat.mul_left_comm, ih ht.le, Nat.descFactorial_succ, Nat.sub_sub, Nat.mul_assoc]

theorem staircase_det (hk : k+r ≤ i+1) {a : Fin r → ℕ} (ha : ∀ b, a b ≤ k) :
    (∏ d : Fin r, (transferProd n j k d.val : ℤ)) * (staircase n i j k a).det =
      (∏ b : Fin r, (prim n i j k (a b) : ℤ)) *
        ∏ b : Fin r, ∏ c ∈ Ioi b, ((a b : ℤ) - (a c : ℤ)) := by
  let v : Fin r → ℤ := fun b => ((j-a b : ℕ) : ℤ)
  have hV := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun d => descPochhammer ℤ d.val) (fun d => descPochhammer_natDegree ℤ d.val)
    (fun d => monic_descPochhammer ℤ d.val)
  have he : (∏ b : Fin r, ∏ c ∈ Ioi b, ((a b : ℤ) - (a c : ℤ))) =
      (vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    refine prod_congr rfl fun b _ => prod_congr rfl fun c _ => ?_
    have hb := ha b
    have hc := ha c
    have hr := b.isLt
    dsimp [v]
    omega
  rw [he, hV, ← Matrix.det_mul_row, ← Matrix.det_mul_column]
  apply congrArg Matrix.det
  ext b d
  simp only [Matrix.of_apply, staircase, v, descPochhammer_eval_eq_descFactorial]
  have hd := d.isLt
  have hs := iter_transfer hij hj (by omega : k+d.val ≤ i) (ha b)
  rw [Nat.mul_comm (Nat.descFactorial _ _)] at hs
  exact_mod_cast hs

theorem staircase_dvd (hk : k+r ≤ i+1) {a : Fin r → ℕ} (ha : ∀ b, a b ≤ k) :
    (∏ d : Fin r, transferProd n j k d.val) ∣
      (∏ b : Fin r, prim n i j k (a b)) *
        ∏ b : Fin r, ∏ c ∈ Ioi b, ((a b : ℤ) - (a c : ℤ)).natAbs := by
  have hd := dvd_mul_right (∏ d : Fin r, (transferProd n j k d.val : ℤ))
    (staircase n i j k a).det
  rw [staircase_det hij hj hk ha, ← Int.natAbs_dvd_natAbs] at hd
  simpa only [Int.natAbs_prod, Int.natAbs_mul, Int.natAbs_natCast] using hd

end Erdos699.PascalBlock
