module

public import Erdos699.EightPascalPrimitive
public import Erdos699.EightResidualDivisor

/-! # An exact transfer between successive Pascal rows

After removing each row's gcd, the coefficient of the next primitive
entry is the lcm of all grid gcds in the current row. This equality
holds for every index, without a counterexample hypothesis.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks.Eight.Residual
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {n i j k a : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2)
include hij hj

theorem common_of_factor (hk : k < i) {c : ℕ} (hc : n-k = c * loss n i j k) :
    c = common n j k := by
  have hl : 0 < loss n i j k := Nat.pos_of_dvd_of_pos (loss_dvd hij hj hk) (by omega)
  have pivot (a : ℕ) (ha : a ≤ k) :
      c * prim n i j (k+1) (a+1) = (j-a) * prim n i j k a := by
    apply Nat.eq_of_mul_eq_mul_left hl
    rw [← Nat.mul_assoc, Nat.mul_comm _ c, ← hc, prim_step hij hj hk ha, Nat.mul_left_comm]
  apply Nat.dvd_antisymm
  · have he : (range (k+1)).gcd (fun b => common n j k * prim n i j k b) =
        common n j k := by
      rw [Finset.gcd_mul_left, prim_gcd hij hj hk.le, Nat.mul_one]
      simp
    rw [← he]
    apply Finset.dvd_gcd
    intro a ha
    have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
    refine dvd_trans ?_ (Nat.mul_dvd_mul_right (dvd_common ha') (prim n i j k a))
    rw [← Nat.gcd_mul_right]
    apply Nat.dvd_gcd
    · rw [hc]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [← pivot a ha']
    exact dvd_mul_right _ _
  · apply Finset.lcm_dvd
    intro a ha
    have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
    have h : Nat.gcd (n-k) (j-a) ∣
        Nat.gcd (c * loss n i j k) (c * prim n i j (k+1) (a+1)) := by
      apply Nat.dvd_gcd
      · rw [← hc]; exact Nat.gcd_dvd_left _ _
      rw [pivot a ha']
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rw [Nat.gcd_mul_left, (loss_coprime hij hj hk (Nat.succ_le_succ ha')).gcd_eq_one,
      Nat.mul_one] at h
    exact h

theorem common_times_loss (hk : k < i) :
    common n j k * loss n i j k = n-k := by
  obtain ⟨c,hc⟩ := loss_dvd hij hj hk
  rw [Nat.mul_comm] at hc
  exact (congrArg (· * loss n i j k) (common_of_factor hij hj hk hc).symm).trans hc.symm

theorem loss_formula (hk : k < i) :
    loss n i j k = (n-k) / common n j k := by
  have hu := Nat.pos_of_dvd_of_pos (common_dvd n j k) (by omega : 0 < n-k)
  rw [← common_times_loss hij hj hk, Nat.mul_div_cancel_left _ hu]

theorem gcd_transfer (hk : k < i) :
    (n-k) * rowGcd n i j (k+1) = common n j k * rowGcd n i j k := by
  rw [← common_times_loss hij hj hk, Nat.mul_assoc, Nat.mul_comm (loss n i j k),
    recover_loss hij hj hk]

theorem primitive_transfer (hk : k < i) (ha : a ≤ k) :
    common n j k * prim n i j (k+1) (a+1) = (j-a) * prim n i j k a := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos (loss_dvd hij hj hk) (by omega))
  rw [← Nat.mul_assoc, Nat.mul_comm _ (common n j k), common_times_loss hij hj hk,
    prim_step hij hj hk ha, Nat.mul_left_comm]

end Erdos699.PascalBlock
