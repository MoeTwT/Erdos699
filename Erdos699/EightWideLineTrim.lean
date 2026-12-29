module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range

/-!
# Reducing the occupied orders to a fixed total

First reserve the required positive or double rows. Allocate the
remaining budget greedily among rows 0, 1, 2 and 5, then choose that many
units on each row without ever increasing an individual multiplicity.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset

set_option Elab.async false
set_option maxHeartbeats 1100000

private theorem trim_row (f : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) (h : k ≤ ∑ i ∈ S, f i) :
    ∃ g : ℕ → ℕ, (∀ i, g i ≤ f i) ∧ (∑ i ∈ S, g i) = k := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [sum_empty] at h
    exact ⟨fun _ => 0,fun i => Nat.zero_le _,by rw [sum_empty]; omega⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨g,hg,hs⟩ := ih (k - f i) (by omega)
    refine ⟨fun j => if j = i then min k (f i) else g j,?_,?_⟩
    · intro j
      dsimp only
      split
      next hj => subst j; exact min_le_right _ _
      next => exact hg j
    rw [sum_insert hi,ite_eq_left rfl]
    have e : (∑ j ∈ S, if j = i then min k (f i) else g j) = ∑ j ∈ S, g j := by
      exact sum_congr rfl fun j hj => ite_eq_right (show j ≠ i by rintro rfl; contradiction)
    rw [e,hs]
    omega

private theorem trim_four {u v w x a b c e n : ℕ}
    (hu : a ≤ u) (hv : b ≤ v) (hw : c ≤ w) (hx : e ≤ x)
    (hl : a+b+c+e ≤ n) (hr : n ≤ u+v+w+x) :
    ∃ i j k l, (a ≤ i ∧ i ≤ u) ∧ (b ≤ j ∧ j ≤ v) ∧ (c ≤ k ∧ k ≤ w) ∧
      (e ≤ l ∧ l ≤ x) ∧ i+j+k+l = n := by
  let i := min u (n-(b+c+e))
  have hi : a ≤ i ∧ i ≤ u ∧ i+(b+c+e) ≤ n ∧ n ≤ i+v+w+x := by unfold i; omega
  let j := min v (n-(i+c+e))
  have hj : b ≤ j ∧ j ≤ v ∧ i+j+(c+e) ≤ n ∧ n ≤ i+j+w+x := by unfold j; omega
  let k := min w (n-(i+j+e))
  have hk : c ≤ k ∧ k ≤ w ∧ i+j+k+e ≤ n ∧ n ≤ i+j+k+x := by unfold k; omega
  exact ⟨i,j,k,n-(i+j+k),⟨hi.1,hi.2.1⟩,⟨hj.1,hj.2.1⟩,⟨hk.1,hk.2.1⟩,
    ⟨by omega,by omega⟩,by omega⟩

theorem trim (f : ℕ → ℕ → ℕ) {d : ℕ} (hd : 6 ≤ d)
    (htot : d+1 ≤ (∑ s ∈ range 8, f 0 s) + (∑ s ∈ range 8, f 1 s) +
      (∑ s ∈ range 8, f 2 s) + (∑ s ∈ range 8, f 5 s))
    (hp : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ ∑ s ∈ range 8, f t s)
    (h7 : 7 ≤ d → 2 ≤ ∑ s ∈ range 8, f 0 s)
    (h8 : d = 8 → (2 ≤ ∑ s ∈ range 8, f 1 s) ∨
      ((2 ≤ ∑ s ∈ range 8, f 2 s) ∧ (2 ≤ ∑ s ∈ range 8, f 5 s))) :
    ∃ g : ℕ → ℕ → ℕ, (∀ t s, g t s ≤ f t s) ∧
      (∀ t ∈ ([3,4,6,7] : List ℕ), g t = f t) ∧
      (∑ s ∈ range 8, g 0 s) + (∑ s ∈ range 8, g 1 s) +
        (∑ s ∈ range 8, g 2 s) + (∑ s ∈ range 8, g 5 s) = d+1 ∧
      (∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ ∑ s ∈ range 8, g t s) ∧
      (7 ≤ d → 2 ≤ ∑ s ∈ range 8, g 0 s) ∧
      (d = 8 → (2 ≤ ∑ s ∈ range 8, g 1 s) ∨
        ((2 ≤ ∑ s ∈ range 8, g 2 s) ∧ (2 ≤ ∑ s ∈ range 8, g 5 s))) := by
  have hp0 := hp 0 (by decide)
  have hp1 := hp 1 (by decide)
  have hp2 := hp 2 (by decide)
  have hp5 := hp 5 (by decide)
  let a := if 7 ≤ d then 2 else 1
  let b := if 2 ≤ ∑ s ∈ range 8, f 1 s then 2 else 1
  let c := if d = 8 ∧ b = 1 then 2 else 1
  have h0 : a ≤ ∑ s ∈ range 8, f 0 s := by unfold a; split <;> omega
  have h1 : b ≤ ∑ s ∈ range 8, f 1 s := by unfold b; split <;> omega
  have hc : c ≤ ∑ s ∈ range 8, f 2 s ∧ c ≤ ∑ s ∈ range 8, f 5 s := by
    unfold c b
    split_ifs <;> omega
  have hmin : a+b+c+c ≤ d+1 := by unfold a c b; split_ifs <;> omega
  obtain ⟨i,j,k,l,hi,hj,hk,hl,heq⟩ := trim_four h0 h1 hc.1 hc.2 hmin htot
  obtain ⟨u,hu,eu⟩ := trim_row (f 0) _ _ hi.2
  obtain ⟨v,hv,ev⟩ := trim_row (f 1) _ _ hj.2
  obtain ⟨w,hw,ew⟩ := trim_row (f 2) _ _ hk.2
  obtain ⟨x,hx,ex⟩ := trim_row (f 5) _ _ hl.2
  let g := fun t => if t = 0 then u else if t = 1 then v else if t = 2 then w else
    if t = 5 then x else f t
  have g0 : g 0 = u := rfl
  have g1 : g 1 = v := rfl
  have g2 : g 2 = w := rfl
  have g5 : g 5 = x := rfl
  refine ⟨g,?_,?_,by rw [g0,g1,g2,g5,eu,ev,ew,ex,heq],?_,?_,?_⟩
  · intro t s
    dsimp only [g]
    split_ifs with h0' h1' h2' h5'
    · subst t; exact hu s
    · subst t; exact hv s
    · subst t; exact hw s
    · subst t; exact hx s
    exact le_rfl
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl|rfl <;> rfl
  · have ha : 1 ≤ a := by unfold a; split <;> decide
    have hb : 1 ≤ b := by unfold b; split <;> decide
    have hcp : 1 ≤ c := by unfold c; split <;> decide
    intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl|rfl
    · rw [g0,eu]; exact ha.trans hi.1
    · rw [g1,ev]; exact hb.trans hj.1
    · rw [g2,ew]; exact hcp.trans hk.1
    rw [g5,ex]; exact hcp.trans hl.1
  · intro h
    rw [g0,eu]
    exact (show 2 ≤ a by simp [a,h]).trans hi.1
  intro h
  rw [g1,g2,g5,ev,ew,ex]
  by_cases hb : b = 1
  · have hcp : 2 ≤ c := by simp [c,h,hb]
    exact Or.inr ⟨hcp.trans hk.1,hcp.trans hl.1⟩
  have hb1 : 1 ≤ b := by unfold b; split <;> decide
  exact Or.inl ((show 2 ≤ b by omega).trans hj.1)

end Erdos699.Peaks.Eight.Quint.Wide
