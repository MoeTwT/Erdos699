module

public import Erdos699.EightGenusOrigin
public import Erdos699.EightHighOrders
public import Erdos699.EightLongLimit
import Mathlib.Tactic.ClearExcept

/-! # The origin has order at most seven on at most twenty-five marks

In particular the alternatives (7,3,8,3), (6,4,8,3) and (7,4,8,4)
drop out of the degree 18, 19 and 20 contact conditions, respectively.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Finset MvPolynomial Nine
set_option Elab.async false
set_option maxHeartbeats 2300000

theorem high_origin_bound {d : ℕ} {μ : GridPt → ℕ}
    (hlo : 16 ≤ d) (hhi : d ≤ 20)
    (hG : (∑ p ∈ triangleGrid, μ p * (μ p-1)) ≤ (d-1)*(d-2))
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25)
    (hfree : FullRows (sectionOrder μ) d) (ho : HighOrders d (occupiedOrders μ)) :
    sectionOrder μ 0 ≤ 7 := by
  have hh := Cut.Price.origin_price hG hN
  have h3 := hfree 3 (by decide)
  have h4 := hfree 4 (by decide)
  have h6 := hfree 6 (by decide)
  have h7 := hfree 7 (by decide)
  have hu : (∑ p ∈ triangleGrid, μ p) = ∑ i ∈ range 8, sectionOrder μ i :=
    Cut.Price.grid_sum μ
  rw [hu] at hh
  simp only [sum_range_succ,sum_range_zero,h3,h4,h6,h7] at hh
  have hd : d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 := by omega
  clear * - hd ho hh
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    simp only [HighOrders,occupiedOrders,Quad.LE] at ho <;> omega

theorem origin_at_25 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ} {P : Finset GridPt}
    (hn : 8 ≤ n) (hf : Prime F) (hlo : 16 ≤ F.totalDegree) (hhi : F.totalDegree ≤ 20)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) (hp : P.card ≤ 25) (hs : ∀ p, 0 < μ p → p ∈ P)
    (hm : ∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hfree : FullRows (sectionOrder μ) F.totalDegree)
    (ho : HighOrders F.totalDegree (occupiedOrders μ)) : sectionOrder μ 0 ≤ 7 := by
  have hq : (n,j) ∉ triangleGrid := by
    intro h
    obtain ⟨⟨t,s⟩,ht,he⟩ := mem_image.mp h
    have htn : t = n := congrArg Prod.fst he
    exact hn.not_gt (htn ▸ mem_range.mp (mem_sigma.mp ht).1)
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25 :=
    (card_le_card (fun p h => hs p (mem_filter.mp h).2)).trans hp
  exact high_origin_bound hlo hhi
    (Cut.Price.genus_energy hf (by omega) hq hz (fun p _ => hm p)) hN hfree ho

end Erdos699.Peaks.Eight.Quint.Geo
