module

public import Erdos699.EightGeoSignedAxisBound
public import Erdos699.EightGeoSignedPicks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Lowering the interpolation orders along one axis

Keep the orders on rows zero and three. Each of the six other rows
meets the chosen axis in one grid point. Lowering the order there by
one saves the original order in conditions. If the point is missing,
the saving is at least as large. The point kept on row three offsets
part of the loss in the score.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Solo ShortSpan TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

namespace AxisPick
open TwentyFour.Axis

def load (k : ℕ) := k * (k+1) / 2

def orders (w : ℕ → ℕ) (keep : ℕ → Bool) (side : Bool) (i : ℕ) (p : GridPt) :=
  if keep p.1 = true then w p.1 else
    if proj side p = i then w p.1 - 1 else w p.1

private theorem lower_load (k : ℕ) : load (k-1) + k = load k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [load,Nat.add_sub_cancel]
    rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
    omega

variable {n j i t : ℕ} {side : Bool} {w : ℕ → ℕ} {keep : ℕ → Bool}

theorem kept (hk : keep t = true) :
    pay n j (fun p => load (orders w keep side i p)) t =
      (rowPoints n j t).card * load (w t) := by
  unfold pay massOf
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by simp only [orders,(mem_rowPoints.mp hp).1,hk,ite_true]

theorem reduced (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hi : i ≤ t) (hk : keep t = false) :
    pay n j (fun p => load (orders w keep side i p)) t + w t ≤ (t+1) * load (w t) := by
  let a := if side then t-i else i
  have ha : a ∈ range (t+1) := by rw [mem_range]; unfold a; split <;> omega
  have hs : strongMarks n j t ⊆ range (t+1) := fun _ h => mem_range.mpr
    (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad ht (mem_filter.mp h).1))
  have he (s : ℕ) :
      load (orders w keep side i (t,s)) + (if s = a then w t else 0) ≤ load (w t) := by
    by_cases h : s = a
    · have hp : proj side (t,s) = i := by
        rw [h]
        cases side <;> simp [proj,a, Nat.sub_sub_self hi]
      simp only [orders,hk,Bool.false_eq_true,ite_false,hp,ite_true,ite_eq_left h,lower_load,le_refl]
    simp only [orders,hk,Bool.false_eq_true,ite_false,ite_eq_right h,add_zero]
    split
    · have := lower_load (w t)
      omega
    exact le_rfl
  have hb := sum_le_sum (s:=range (t+1)) fun s _ => he s
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left ha,sum_const,smul_eq_mul,card_range] at hb
  rw [pay,massOf,rowPoints_sum]
  exact (Nat.add_le_add_right (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Nat.zero_le _)) _).trans hb

theorem retained {p : GridPt} (hp : p ∈ points n j) (hk : keep p.1 = true)
    (ha : proj side p = i) (v : GridPt → ℕ) :
    massOf (fun q => w q.1 * v q) (points n j) + v p ≤
      massOf (fun q => orders w keep side i q * v q) (points n j) +
      massOf (charge v side i) (points n j) := by
  have h (q : GridPt) :
      w q.1 * v q + (if q = p then v p else 0) ≤
        orders w keep side i q * v q + charge v side i q := by
    by_cases e : q = p
    · subst q
      simp [orders,hk,charge,ha]
    rw [ite_eq_right e,add_zero,orders,charge]
    split
    · exact Nat.le_add_right _ _
    split
    · rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_add_right _ _
  have he := sum_le_sum (s:=points n j) fun q _ => h q
  rwa [sum_add_distrib,sum_ite_eq',ite_eq_left hp,sum_add_distrib] at he

theorem row_mass (w : ℕ → ℕ) (v : GridPt → ℕ) (n j t : ℕ) :
    pay n j (fun q => w q.1 * v q) t = w t * massOf v (rowPoints n j t) := by
  unfold pay massOf
  rw [mul_sum]
  exact sum_congr rfl fun q hq => by simp only [(mem_rowPoints.mp hq).1]

def fixedRows (t : ℕ) : Bool := t == 0 || t == 3

def profile (u v : ℕ) : ℕ → ℕ
  | 0 => u
  | 1 => v
  | 2 => 1
  | 3 => 8
  | 4 => 3
  | 5 => 1
  | _ => 2

theorem fits (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : (rowPoints n j 3).card = 2) (hi : i ≤ 1)
    {u v : ℕ} (hu : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) :
    massOf (fun p => load (orders (profile u v) fixedRows side i p)) (points n j) ≤ 169 := by
  have h (t : ℕ) (ht : t < 8) (hi' : 1 ≤ t) (hk : fixedRows t = false) :=
    reduced (side:=side) (w:=profile u v) hij hj hbad ht (hi.trans hi') hk
  have h0 := kept (n:=n) (j:=j) (w:=profile u v) (side:=side) (i:=i)
    (show fixedRows 0 = true by rfl)
  have h1 := h 1 (by decide) (by decide) (by rfl)
  have h2 := h 2 (by decide) (by decide) (by rfl)
  have h3 := kept (n:=n) (j:=j) (w:=profile u v) (side:=side) (i:=i)
    (show fixedRows 3 = true by rfl)
  have h4 := h 4 (by decide) (by decide) (by rfl)
  have h5 := h 5 (by decide) (by decide) (by rfl)
  have h6 := h 6 (by decide) (by decide) (by rfl)
  have h7 := h 7 (by decide) (by decide) (by rfl)
  have h0' := rowPoints_le hij hj hbad (by decide : 0 < 8)
  rw [split_rows]
  rw [hc] at h3
  clear * - h0 h1 h2 h3 h4 h5 h6 h7 h0' hu
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [profile,load] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;> omega

end AxisPick
open AxisPick

theorem axis_two_pick {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : (rowPoints n j 3).card = 2)
    {u v : ℕ} (hu : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) :
    ∃ c z, Pick (score n j) (points n j) c z ∧ c ≤ 169 ∧
      u*axisRow n j 0 + v*axisRow n j 1 + axisRow n j 2 + 8*axisRow n j 3 +
      3*axisRow n j 4 + axisRow n j 5 + 2*axisRow n j 6 + 2*axisRow n j 7 ≤ z+502007 := by
  have hpl : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  obtain ⟨p,hp,hm⟩ := exists_max_image (rowPoints n j 3) (score n j) (card_pos.mp (by omega))
  have htop : 497995 ≤ score n j p := by
    have hl := row_low hij hj hbad hpl (by decide : 3 ∈ frees)
    have he := sum_le_sum hm
    rw [sum_const,smul_eq_mul,hc] at he
    rw [hc] at hl
    clear * - he hl
    omega
  obtain ⟨hpt,hps⟩ := Axis.row_bounds hij hj hbad (by decide : 3 < 8) hp
  obtain ⟨side,hi⟩ : ∃ side, Axis.proj side p ≤ 1 := by
    by_cases h : p.2 ≤ 1
    · exact ⟨false,h⟩
    exact ⟨true, show p.1 - p.2 ≤ 1 by omega⟩
  let i := Axis.proj side p
  let m := AxisPick.orders (profile u v) fixedRows side i
  have hkeep : fixedRows p.1 = true := by rw [hpt]; rfl
  have hl := retained (w:=profile u v) (side:=side) (i:=i)
    (rowPoints_subset (by decide : 3 < 8) hp) hkeep rfl (score n j)
  have hhigh := Axis.high hij hj hbad hpl side i hi
  refine ⟨_,_,⟨m,le_rfl,le_rfl⟩,fits hij hj hbad hc hi hu,?_⟩
  rw [Axis.split_rows] at hl
  simp only [row_mass (profile u v) (score n j) n j] at hl
  simp only [profile,one_mul] at hl
  change _ ≤ massOf (fun q => m q * score n j q) (points n j) + 502007
  clear * - hl hhigh htop m
  unfold axisRow
  dsimp only [m]
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive
