module

public import Erdos699.EightTransfer
public import Erdos699.EightProfileBoxRows

/-!
# Transferring orders across the staggered cover

Only the first and last rows in a chain are used for the upper
bound on its span. The intervening growth estimates allow the
offsets and the second index to vary freely.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Transfer
open Finset Slots Nine ProfileCover ProfileSpeed ProfileSpeed.Refined

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

def floorAt (t : Cell) :=
  let z := (reconstructed t).map lower
  min (min (max 98584 z.a) (max 152584 z.b)) (min (max 82585 z.c) (max 148584 z.d))

def lengthBound (B P Q : ℕ) : List ℕ → ℕ
  | [] => 29
  | k :: l => if B*Q^k ≤ P^k then k else lengthBound B P Q l

theorem length_spec {B P Q : ℕ} (h : B*Q^29 ≤ P^29) (l : List ℕ) :
    B*Q^(lengthBound B P Q l) ≤ P^(lengthBound B P Q l) := by
  induction l with
  | nil => exact h
  | cons k l ih =>
    rw [lengthBound]
    split
    · assumption
    · exact ih

def rate (t : Cell) := max (16*4000004) (13*speed (reconstructed t))

def cost (t : Cell) := lengthBound (span (floorAt t)) (rate t) (13*4000004)
  [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]

theorem cost_spec (t : Cell) :
    span (floorAt t) * (13*4000004)^(cost t) ≤ (rate t)^(cost t) := by
  have hs : span (floorAt t) ≤ 394 := by
    have hb : 82585 ≤ floorAt t := by simp only [floorAt, le_min_iff]; omega
    unfold span bonus
    have hw : 5013000/(12600+120584*floorAt t/1000000) < 394 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  apply length_spec
  exact (Nat.mul_le_mul_right _ hs).trans ((by decide :
    394*(13*4000004)^29 ≤ (16*4000004)^29).trans (Nat.pow_le_pow_left (le_max_left _ _) _))

theorem total_cost : (∑ t ∈ retained, cost t) = 4746 := by decide +kernel

end Erdos699.Peaks.Eight.Transfer
