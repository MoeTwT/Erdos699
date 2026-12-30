module

public import Erdos699.EightLiftJoint76
import all Erdos699.EightExactRowProduct

/-! # Blocks forced away from both ends and from the midpoint

At an active cell strip off the longest block which lifts one of the
three factors. All longer blocks must split strictly inside, off the
midpoint. The product below counts only the remaining levels, once each.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1100000000

local instance testLift (n j p t s e r : ℕ) : Decidable (extra n j p t s e r) := by
  unfold extra
  infer_instance

def reach (n j p t s e : ℕ) :=
  if need t s = 0 then e else Nat.findGreatest (extra n j p t s e) e

def remainderOrder (n j p : ℕ) :=
  depth n 8 p - reach n j p (slot n p) (j % top n 8 p) (depth n 8 p)

def support (n j : ℕ) :=
  ((n.choose 8).primeFactors.filter (fun p => 8 < p)).filter
    (fun p => 0 < remainderOrder n j p)

def mass (n j : ℕ) := ∏ p ∈ support n j, p ^ remainderOrder n j p

theorem loss_eq (n j : ℕ) :
    loss n j = ∏ p ∈ support n j,
      (p ^ remainderOrder n j p) ^ need (slot n p) (j % top n 8 p) := by
  rw [support,prod_filter,loss,deficit]
  apply prod_congr rfl
  intro p _
  have h : deficitFactor n j left right slope p =
      (p ^ remainderOrder n j p) ^ need (slot n p) (j % top n 8 p) := by
    unfold deficitFactor remainderOrder
    dsimp only
    by_cases hz : need (slot n p) (j % top n 8 p) = 0
    · rw [hz,pow_zero]
      unfold shortfall
      unfold need at hz
      rw [hz,pow_zero]
    rw [reach,ite_eq_right hz]
    rfl
  rw [h]
  split
  · rfl
  rename_i h0
  rw [Nat.eq_zero_of_not_pos h0,pow_zero,one_pow]

variable {n j p : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem support_cell (h : p ∈ support n j) :
    p.Prime ∧ 8 < p ∧ 0 < depth n 8 p ∧ j % top n 8 p ≤ slot n p ∧
      0 < need (slot n p) (j % top n 8 p) := by
  obtain ⟨hp,hrem⟩ := mem_filter.mp h
  obtain ⟨hh,h8⟩ := mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hh
  unfold remainderOrder at hrem
  have he : 0 < depth n 8 p := by omega
  have hs := (label_of_top hij hj hbad hprime h8 (slot_lt n p) (slot_dvd n p) he).2.1
  refine ⟨hprime,h8,he,hs,Nat.pos_of_ne_zero fun hz => ?_⟩
  rw [reach,ite_eq_left hz,Nat.sub_self] at hrem
  exact Nat.lt_irrefl 0 hrem

theorem mass_lower (hr : residues n 3 = ⟨5,1,0,2⟩) : n^247921 < mass n j ^ 6000000 := by
  apply (loss_lower hij hj hbad hr).trans_le
  rw [show 6000000 = 6*1000000 by decide, pow_mul]
  apply Nat.pow_le_pow_left
  rw [loss_eq,mass,← prod_pow]
  apply prod_le_prod
  intro p hp
  obtain ⟨hprime,_,_,hs,_⟩ := support_cell hij hj hbad hp
  have hc : ∀ t ∈ range 8, cap t ≤ 6 := by decide +kernel
  exact Nat.pow_le_pow_right (pow_pos hprime.pos _) ((need_le_cap _ (mem_range.mpr (slot_lt n p))
    _ (mem_range.mpr (Nat.lt_succ_of_le hs))).trans (hc _ (mem_range.mpr (slot_lt n p))))

theorem support_nonempty (hr : residues n 3 = ⟨5,1,0,2⟩) : (support n j).Nonempty := by
  have hw := mass_lower hij hj hbad hr
  by_contra he
  rw [mass,not_nonempty_iff_eq_empty.mp he,prod_empty,one_pow] at hw
  exact hw.not_ge (pow_pos (by clear * - hij hj; omega : 0 < n) _)

end Erdos699.Peaks.Eight.LiftDigit.Joint76
