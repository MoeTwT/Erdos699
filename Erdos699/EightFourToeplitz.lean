module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binomial Toeplitz determinants

Eliminating entries below the first pivot replaces the binomial row
index N by N + 1. The extended coefficient also handles negative lower
indices, so there is no restriction on the size of the minor.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Toeplitz
open Matrix Finset
set_option maxHeartbeats 2000000

variable {K : Type*} [Field K] [CharZero K]

def entry (K : Type*) [Field K] (N r j : ℕ) : K :=
  if j ≤ r then (N.choose (r-j) : K) else 0

def binomial (K : Type*) [Field K] (N m l : ℕ) : Matrix (Fin l) (Fin l) K :=
  Matrix.of fun i j => entry K N (m + i.val) j.val

private theorem eliminate (N r j : ℕ) :
    ((r:K)+1) * entry K N (r+1) j - ((N:K)-r) * entry K N r j =
      (j:K) * entry K (N+1) (r+1) j := by
  by_cases h : j ≤ r
  · let k := r-j
    have ht : r = k + j := (Nat.sub_add_cancel h).symm
    have hj : (N+1:K) * (N.choose k : K) = ((N+1).choose (k+1) : K) * (k+1:K) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N k
    unfold entry
    rw [ite_eq_left h, ite_eq_left (by omega : j ≤ r+1), ite_eq_left (by omega : j ≤ r+1),
      show r+1-j = k+1 by omega]
    change ((r:K)+1) * (N.choose (k+1):K) - ((N:K)-r) * (N.choose k:K) =
      (j:K) * ((N+1).choose (k+1):K)
    rw [Nat.choose_succ_succ, Nat.cast_add] at hj ⊢
    rw [ht, Nat.cast_add]
    linear_combination -hj
  · by_cases he : j = r+1
    · subst j
      simp [entry]
    · simp [entry, h, show ¬j ≤ r+1 by omega]

private def step (K : Type*) [Field K] (N m l : ℕ) : Matrix (Fin (l+1)) (Fin (l+1)) K :=
  of fun i j => (if j = i then (if i = 0 then 1 else (m:K)+i.val) else 0) -
    (if j.val+1 = i.val then (N:K)+1-m-i.val else 0)

omit [CharZero K] in
private theorem det_step (N m l : ℕ) :
    (step K N m l).det = ∏ i : Fin l, ((m:K)+i.val+1) := by
  rw [det_of_isLowerTriangular, Fin.prod_univ_succ]
  · simp [step,add_assoc]
  · intro i j hij
    change i < j at hij
    simp [step, hij.ne', show j.val+1 ≠ i.val by omega]

private theorem lower_entry (N m l : ℕ) (i : Fin l) (j : Fin (l+1)) :
    (step K N m l * binomial K N m (l+1)) i.succ j =
      (j.val:K) * entry K (N+1) (m+i.val+1) j.val := by
  rw [Matrix.mul_apply]
  simp only [step,binomial,of_apply,Fin.succ_ne_zero,ite_false,Fin.val_succ,
    Nat.add_right_cancel_iff,show ∀ a : Fin (l+1), a.val = i.val ↔ a = i.castSucc from
      fun a => ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩, sub_mul,ite_mul,zero_mul,sum_sub_distrib, sum_ite_eq',
      mem_univ,ite_true,Fin.val_castSucc]
  convert eliminate (K:=K) N (m+i.val) j.val using 1
  push_cast
  rw [Nat.add_assoc m i.val 1]
  ring

theorem recurrence (N m l : ℕ) :
    (∏ i : Fin l, ((m:K)+i.val+1)) * (binomial K N m (l+1)).det =
    (N.choose m : K) * ((∏ i : Fin l, ((i.val:K)+1)) * (binomial K (N+1) m l).det) := by
  rw [← det_step, ← det_mul, det_succ_column_zero, Fin.sum_univ_succ]
  have hh : (step K N m l * binomial K N m (l+1)) 0 0 = (N.choose m : K) := by
    simp [Matrix.mul_apply,step,binomial,entry]
  have hz : (∑ i : Fin l, (-1:K) ^ (i.succ.val) *
      (step K N m l * binomial K N m (l+1)) i.succ 0 *
      ((step K N m l * binomial K N m (l+1)).submatrix i.succ.succAbove Fin.succ).det) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [lower_entry];simp
  rw [hz,add_zero,hh,Fin.val_zero,pow_zero,one_mul,← det_mul_row]
  congr 2
  ext i j
  rw [submatrix_apply, Fin.succAbove_zero, lower_entry, of_apply]
  simp [binomial,entry]

end Erdos699.Peaks.Eight.FourPoint.Toeplitz
