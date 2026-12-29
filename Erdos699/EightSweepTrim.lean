module

public import Erdos699.EightWideLineTrim
import all Erdos699.EightWideLineTrim

/-! # Trimming with a reserve on the first two rows -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep
open Finset

set_option Elab.async false
set_option maxHeartbeats 1400000

theorem trim (f : ℕ → ℕ → ℕ) {d : ℕ} (hd : 6 ≤ d)
    (htot : d+1 ≤ (∑ s ∈ range 8, f 0 s) + (∑ s ∈ range 8, f 1 s) +
      (∑ s ∈ range 8, f 2 s) + (∑ s ∈ range 8, f 5 s))
    (hp : ∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ ∑ s ∈ range 8, f t s)
    (h7 : 7 ≤ d → 2 ≤ ∑ s ∈ range 8, f 0 s)
    (h8 : d = 8 → 4 ≤ (∑ s ∈ range 8, f 0 s) + ∑ s ∈ range 8, f 1 s) :
    ∃ g : ℕ → ℕ → ℕ, (∀ t s, g t s ≤ f t s) ∧
      (∀ t ∈ ([3,4,6,7] : List ℕ), g t = f t) ∧
      (∑ s ∈ range 8, g 0 s) + (∑ s ∈ range 8, g 1 s) +
        (∑ s ∈ range 8, g 2 s) + (∑ s ∈ range 8, g 5 s) = d+1 ∧
      (∀ t ∈ ({0,1,2,5} : Finset ℕ), 1 ≤ ∑ s ∈ range 8, g t s) ∧
      (7 ≤ d → 2 ≤ ∑ s ∈ range 8, g 0 s) ∧
      (d = 8 → 4 ≤ (∑ s ∈ range 8, g 0 s) + ∑ s ∈ range 8, g 1 s) := by
  have hp0 := hp 0 (by decide)
  have hp1 := hp 1 (by decide)
  have hp2 := hp 2 (by decide)
  have hp5 := hp 5 (by decide)
  let b := if 2 ≤ ∑ s ∈ range 8, f 1 s then 2 else 1
  let a := if d = 8 ∧ b = 1 then 3 else if 7 ≤ d then 2 else 1
  have h0 : a ≤ ∑ s ∈ range 8, f 0 s := by unfold a b; split_ifs <;> omega
  have h1 : b ≤ ∑ s ∈ range 8, f 1 s := by unfold b; split <;> omega
  have hmin : a+b+1+1 ≤ d+1 := by unfold a b; split_ifs <;> omega
  obtain ⟨i,j,k,l,hi,hj,hk,hl,heq⟩ := trim_four h0 h1 hp2 hp5 hmin htot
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
  · have ha : 1 ≤ a := by unfold a; split_ifs <;> decide
    have hb : 1 ≤ b := by unfold b; split <;> decide
    intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl|rfl
    · rw [g0,eu]; exact ha.trans hi.1
    · rw [g1,ev]; exact hb.trans hj.1
    · rw [g2,ew]; exact hk.1
    rw [g5,ex]; exact hl.1
  · intro h
    rw [g0,eu]
    exact (show 2 ≤ a by unfold a; split_ifs <;> omega).trans hi.1
  intro h
  rw [g0,g1,eu,ev]
  have hab : 4 ≤ a+b := by unfold a b; split_ifs <;> omega
  omega

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
