module

public import Erdos699.EightJetBand

/-! # Choosing a single step towards the maximal row data -/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Finset RowMove

set_option Elab.async false
set_option maxHeartbeats 140000

private theorem gap_down (a b x y : ℕ) (hb : b < a)
    (h : x + (a-b+(b-a)) = y + (a-1-b+(b-(a-1)))) : x < y := by omega

private theorem gap_up (a b x y : ℕ) (hb : a < b)
    (h : x + (a-b+(b-a)) = y + (a+1-b+(b-(a+1)))) : x < y := by omega

theorem adjust (r : Fin 8 → ℕ) (hr : ∀ i ∉ free, r i = core i) :
    r = core ∨
    (∃ t ∈ free, distance (updateRow r t (r t+1)) < distance r) ∨
    (∃ t ∈ free, distance (updateRow r t (r t-1)) < distance r ∧
      load r + 51 < (t.val+1)*r t) := by
  by_cases hlo : ∀ t ∈ free, core t ≤ r t
  · by_cases hhi : ∀ t ∈ free, (t.val+1)*r t ≤ load r + 51
    · left
      funext t
      by_cases ht : t ∈ free
      · exact (upper r hhi t ht).antisymm (hlo t ht)
      · exact hr t ht
    obtain ⟨t,ht⟩ := not_forall.mp hhi
    obtain ⟨ht,htop⟩ := not_imp.mp ht
    have hsum : 126 ≤ load r := (show load core = 126 by decide +kernel).symm.le.trans (sum_le_sum hlo)
    have hbase : (t.val+1)*core t ≤ 177 := (by
      decide +kernel : ∀ z ∈ free, (z.val+1)*core z ≤ 177) t ht
    have ht' : core t < r t := by
      by_contra! hle
      exact htop ((Nat.mul_le_mul_left (t.val+1) hle).trans
        (hbase.trans (Nat.add_le_add_right hsum 51)))
    exact .inr (.inr ⟨t,ht,gap_down _ _ _ _ ht' (move r t ht (r t-1) hr).2.1,lt_of_not_ge htop⟩)
  obtain ⟨t,ht⟩ := not_forall.mp hlo
  obtain ⟨ht,ht'⟩ := not_imp.mp ht
  exact .inr (.inl ⟨t,ht,gap_up (r t) (core t) _ _ (lt_of_not_ge ht') (move r t ht (r t+1) hr).2.1⟩)

end Erdos699.JetCover.Grid.Seven
