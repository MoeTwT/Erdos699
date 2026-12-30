module

public import Erdos699.EightTangentCompare
public import Erdos699.EightTangentCell
public import Erdos699.EightTangentCellGcd

/-! # One cell defeats every choice of two directions

The directions may vary from one residue point to another. Choose
a putative covering pair independently at every point, then apply
the product estimate to this single assignment.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 1000000000

def pair (v w : Dir) : Field := fun _ _ i => if i = 0 then v else w

theorem pair_good {v w : Dir} (hv : small v) (hw : small w) : admissible (pair v w) := by
  intro t s u _ _ _
  unfold pair
  split <;> assumption

theorem weight_sum : (∑ t ∈ range 8, ∑ _s ∈ range (t+1), orders t / 3) = 44 := by
  decide +kernel

private theorem aggregate {n j : ℕ} (V : Field)
    (h : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < orders t / 3 →
      cellMass n j t s V ^ 44000000 ≤ n^89841) :
    (∏ t ∈ range 8, ∏ s ∈ range (t+1), cellMass n j t s V ^ (orders t / 3))^44000000 ≤
      (n^89841)^44 := by
  rw [← weight_sum,← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro t ht
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro s hs
  rw [pow_right_comm]
  rcases Nat.eq_zero_or_pos (orders t / 3) with hz|hz
  · rw [hz,pow_zero,pow_zero]
  exact Nat.pow_le_pow_left (h t s (mem_range.mp ht) (Nat.le_of_lt_succ (mem_range.mp hs)) hz) _

def resists (n j t s : ℕ) : Prop :=
  ∀ v w : Dir, small v → small w → n^89841 < cellMass n j t s (pair v w)^44000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr


theorem resistant_cell : ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < orders t / 3 ∧ resists n j t s := by
  classical
  by_contra hno
  have pick (t s : ℕ) : ∃ W : Field, admissible W ∧
      (t < 8 → s ≤ t → 0 < orders t / 3 → cellMass n j t s W ^ 44000000 ≤ n^89841) := by
    by_cases hc : t < 8 ∧ s ≤ t ∧ 0 < orders t / 3
    · have hh : ¬resists n j t s := fun h => hno ⟨t,s,hc.1,hc.2.1,hc.2.2,h⟩
      unfold resists at hh
      push Not at hh
      obtain ⟨v,w,hv,hw,hval⟩ := hh
      exact ⟨pair v w,pair_good hv hw,fun _ _ _ => hval⟩
    exact ⟨pair (1,0) (1,0),pair_good (by unfold small; decide) (by unfold small; decide),
      fun ht hs hx => (hc ⟨ht,hs,hx⟩).elim⟩
  choose W hw hW using pick
  let V : Field := fun t s u => W t s t s u
  have hv : admissible V := fun t s u ht hs hu => hw t s t s u ht hs hu
  have hle : missing n j V ^ 44000000 ≤ (n^89841)^44 := by
    rw [missing_eq_cells hij hj hbad V]
    apply aggregate
    intro t s ht hs hx
    rw [cellMass_congr (V:=V) (W:=W t s) (t:=t) (s:=s) (fun _ _ => rfl)]
    exact hW t s ht hs hx
  have hlt := Nat.pow_lt_pow_left (missing_bound hij hj hbad hr V hv) (by decide : 44 ≠ 0)
  rw [show 44000000 = 1000000 * 44 by decide, pow_mul (missing n j V)] at hle
  exact hlt.not_ge hle

end Erdos699.Peaks.Eight.Quint.Pencil
