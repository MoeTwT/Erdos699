module

public import Erdos699.JetGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ClearExcept

/-! # Budgets in the genus argument

At one point of order k the cost of contact r is at most
tri r − tri (r−k). For any budget z, taking the least r with k r ≥ z
always fits, even when the chosen contact is less than k.
-/

@[expose] public section
namespace Erdos699.JetCover.Intersection
open Finset
set_option Elab.async false
set_option maxHeartbeats 1400000

private theorem tri_step (u : ℕ) : tri (u+1) = tri u + (u+1) := by
  have : 2 * tri (u+1) = 2 * (tri u + (u+1)) := by
    rw [Nat.mul_add 2 (tri u),two_mul_tri,two_mul_tri]
    ring
  omega

private theorem contact_step (k i : ℕ) (hk : 0 < k) :
    tri (i+1) ≤ k*i+1 + tri (i+1-k) := by
  suffices 2*tri (i+1) ≤ 2*(k*i+1) + 2*tri (i+1-k) by omega
  rw [two_mul_tri,two_mul_tri]
  by_cases hu : k ≤ i+1
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hu
    rw [hj,Nat.add_sub_cancel_left]
    have he : k*k+2 ≥ 3*k := by
      by_cases h : k = 1
      · subst k; decide
      nlinarith [Nat.mul_le_mul_right k (show 2 ≤ k by omega),
        Nat.mul_le_mul (show 2 ≤ k by omega) (show 1 ≤ k-1 by omega)]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : i+1 ≤ k)]
    nlinarith [Nat.mul_le_mul_right i (show i+1 ≤ k by omega),Nat.le_mul_self i]

theorem fill_budget (z k : ℕ) (hk : 0 < k) :
    ∃ r : ℕ, z ≤ k*r ∧ tri r ≤ z + tri (r-k) := by
  have hex : ∃ r : ℕ, z ≤ k*r := ⟨z,Nat.le_mul_of_pos_left z hk⟩
  let r := Nat.find hex
  have hr : z ≤ k*r := Nat.find_spec hex
  refine ⟨r,hr,?_⟩
  cases he : r with
  | zero => simp [tri]
  | succ i =>
    have hh : ¬ z ≤ k*i := Nat.find_min hex (show i < r by omega)
    exact (contact_step k i hk).trans (by omega)

theorem genus_budget (d : ℕ) (hd : 2 ≤ d) :
    tri d = tri (d-2) + (2*d-1) ∧ d*(d-1) = tri (d-2) + tri d - 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2+a-2 = a by omega,show 2+a-1 = a+1 by omega]
  have h₁ := two_mul_tri a
  have h₂ := two_mul_tri (2+a)
  have e : 2*tri (2+a) = 2*tri a + 2*(2*a+3) := by rw [h₁,h₂]; ring
  have h : 2*((2+a)*(a+1)) + 2 = 2*tri a + 2*tri (2+a) := by rw [h₁,h₂]; ring
  omega

theorem trim_budget {ι : Type} [Fintype ι] {d g : ℕ} (w : ι → ℕ)
    (hw : ∀ i, w i < d) (ht : g < ∑ i, tri (w i)) :
    ∃ v : ι → ℕ, (∀ i, v i ≤ w i) ∧ g < ∑ i, tri (v i) ∧
      (∑ i, tri (v i)) ≤ g+d := by
  classical
  induction h : (∑ i, tri (w i)) using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn : n ≤ g+d
    · exact ⟨w,fun _ => le_rfl,ht,h ▸ hn⟩
    have hne : ∃ i, w i ≠ 0 := by
      by_contra! hz
      simp [hz,tri] at ht
    obtain ⟨i,hi⟩ := hne
    let w' (j : ι) := if j = i then w i - 1 else w j
    have hw' (j) : w' j ≤ w j := by unfold w';split <;> subst_vars <;> omega
    have hdrop : (∑ j, tri (w' j)) + w i = n := by
      calc
        _ = ∑ j, (tri (w' j) + if j = i then w i else 0) := by
          simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
        _ = ∑ j, tri (w j) := sum_congr rfl fun j _ => by
          by_cases hji : j = i
          · subst j
            have hh := tri_step (w i-1)
            rw [Nat.sub_add_cancel (show 1 ≤ w i by omega)] at hh
            simpa only [w',↓reduceIte] using hh.symm
          · simp [w',hji]
        _ = n := h
    have hdi := hw i
    obtain ⟨v,hv,hg,hb⟩ := ih (∑ j, tri (w' j)) (by omega) w'
      (fun j => lt_of_le_of_lt (hw' j) (hw j)) (by omega) rfl
    exact ⟨v,fun j => (hv j).trans (hw' j),hg,hb⟩

end Erdos699.JetCover.Intersection
