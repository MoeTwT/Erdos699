module

public import Erdos699.EightGenusExtract
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A three-point middle section in row seven

Write m for the sum of the orders on rows zero and one. The
hypothesis 2m > d provides enough extra mass for Cauchy–Schwarz
on six rows when d ≥ 23. In degrees 21 and 22 use integer tangent
bounds for each term of the genus sum. Reflection interchanges
the two possible middle triples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset CutGrid
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000

namespace CentralSeven

private def area := triangleGrid.filter (fun p => p.1 ∈ ({0,1,3,4,6,7} : Finset ℕ))

private def mass (μ : GridPt → ℕ) := sectionOrder μ 0 + sectionOrder μ 1

private theorem area_sum (f : GridPt → ℕ) :
    ∑ p ∈ area, f p = mass f + sectionOrder f 3 + sectionOrder f 4 +
        sectionOrder f 6 + sectionOrder f 7 := by
  rw [area,sum_filter,Cut.Price.grid_sum]
  simp [sum_range_succ,sectionOrder,mass]

/-- Combine the full rows with multipliers 20, 24, 6 and 38 and
the three moment identities with multipliers 11, −6 and 1. -/
private def weight : GridPt → ℕ
  | (0,_) | (1,_) => 16
  | (3,0) => 20
  | (3,2) => 24
  | (3,_) => 23
  | (4,0) => 24
  | (4,1) => 17
  | (4,2) => 14
  | (4,3) => 15
  | (4,4) => 20
  | (6,0) => 6
  | (6,1) => 15
  | (6,2) => 20
  | (6,3) => 21
  | (6,4) => 18
  | (6,5) => 11
  | (7,2) | (7,4) => 30
  | (7,3) => 29
  | _ => 0

private def tangent : Cut.Row :=
  [-138, -138,-138, 0,0,0, -198,-229,-240,-231, -230,-159,-128,-137,-186,
   0,0,0,0,0,0, -46,-135,-184,-193,-162,-91,0, 0,0,-285,-276,-287,0,0,0]

private theorem forms {d : ℕ} {μ : GridPt → ℕ}
    (hs : FullRows (sectionOrder μ) d) (hv : Vertical μ)
    (hc : ∀ s ∈ range 8, s ∉ ({2,3,4} : Finset ℕ) → μ (7,s) = 0) :
    88*d + 16*mass μ ≤ ∑ p ∈ area, weight p * μ p ∧
    Cut.dot (CutGrid.entries μ) tangent + 837*(d:ℤ) + 138*(mass μ:ℤ) ≤ 0 := by
  have h3 := hs 3 (by decide)
  have h4 := hs 4 (by decide)
  have h6 := hs 6 (by decide)
  have h7 := hs 7 (by decide)
  have h70 := hc 0 (by decide) (by decide)
  have h71 := hc 1 (by decide) (by decide)
  have h75 := hc 5 (by decide) (by decide)
  have h76 := hc 6 (by decide) (by decide)
  have h77 := hc 7 (by decide) (by decide)
  obtain ⟨a,b,c⟩ := hv
  rw [area_sum]
  norm_num [mass,sectionOrder,fstRow,sndRow,Wide.first,Wide.second,sum_range_succ,
    weight,tangent,CutGrid.entries,CutGrid.pts,Cut.dot,h70,h71,h75,h76,h77] at h3 h4 h6 h7 a b c ⊢
  constructor <;> linarith only [h3,h4,h6,h7,a,b,c,Nat.zero_le (μ (6,6))]

private theorem small_arith {a b u : ℕ} {x : ℤ} (lo : 21 ≤ a) (hi : a ≤ 22)
    (h1 : a < 2*b) (h2 : u ≤ (a-1)*(a-2))
    (h3 : x + 837*(a:ℤ) + 138*(b:ℤ) ≤ 0) (h4 : -10352 ≤ x + (23:ℤ)*u) : False := by
  rcases (show a = 21 ∨ a = 22 by omega) with rfl | rfl <;> norm_num at h2 <;> omega

private theorem small {d : ℕ} {μ : GridPt → ℕ}
    (hs : FullRows (sectionOrder μ) d) (hv : Vertical μ)
    (hc : ∀ s ∈ range 8, s ∉ ({2,3,4} : Finset ℕ) → μ (7,s) = 0)
    (hg : Cut.Price.energy (CutGrid.entries μ) ≤ (d-1)*(d-2)) (h01 : d < 2*mass μ)
    (lo : 21 ≤ d) (hi : d ≤ 22) : False := by
  have h := (forms hs hv hc).2
  have hb := Cut.Price.list_bound (by decide : 0 < 23) 0 (CutGrid.entries μ) tangent
  have hv' : (tangent.map (Cut.Price.floorCost 23 0)).sum = -10352 := by decide +kernel
  rw [hv',Nat.cast_zero,zero_mul,add_zero] at hb
  exact small_arith lo hi h01 hg h hb

private theorem large {d : ℕ} {μ : GridPt → ℕ}
    (hs : FullRows (sectionOrder μ) d) (hv : Vertical μ)
    (hc : ∀ s ∈ range 8, s ∉ ({2,3,4} : Finset ℕ) → μ (7,s) = 0)
    (hg : Cut.Price.energy (CutGrid.entries μ) ≤ (d-1)*(d-2)) (h01 : d < 2*mass μ)
    (lo : 23 ≤ d) : False := by
  have he : (∑ p ∈ area, μ p * (μ p - 1)) ≤ (d-1)*(d-2) := by
    rw [energy_entries] at hg
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans hg
  have hsq : (∑ p ∈ area, μ p ^ 2) ≤ (d-1)*(d-2) + 4*d + mass μ := by
    have h (x : ℕ) : x^2 = x*(x-1)+x := by
      cases x with
      | zero => rfl
      | succ y => rw [Nat.succ_sub_one]; ring
    rw [sum_congr rfl (fun p (_ : p ∈ area) => h (μ p)),sum_add_distrib,area_sum μ,
      hs 3 (by decide),hs 4 (by decide),hs 6 (by decide),hs 7 (by decide)]
    apply (Nat.add_le_add_right he _).trans
    exact le_of_eq (by ring)
  have hnorm : (∑ p ∈ area, weight p ^ 2) = 8676 := by decide +kernel
  have hb := (Nat.pow_le_pow_left (forms hs hv hc).1 2).trans
    ((sum_mul_sq_le_sq_mul_sq area weight μ).trans (Nat.mul_le_mul hnorm.le hsq))
  clear * - lo h01 hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 24+k ≤ 2*mass μ by omega)
  have he : 2*(88*(23+k)+16*mass μ) = 4432 + 192*k + 16*z := by omega
  have ht := Nat.mul_le_mul_left 4 hb
  rw [show 4*(88*(23+k)+16*mass μ)^2 = (2*(88*(23+k)+16*mass μ))^2 by ring, he,
    show 23+k-1=22+k by omega, show 23+k-2=21+k by omega] at ht
  nlinarith [Nat.zero_le (k*z)]

end CentralSeven

theorem no_central_seven {F : Biv} {μ : GridPt → ℕ} {n j d : ℕ}
    (hij : 8 < j) (hf : Prime F) (hd : F.totalDegree = d) (hlo : 21 ≤ d)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d)
    (h01 : d < 2*(sectionOrder μ 0 + sectionOrder μ 1))
    (hc : (∀ s ∈ range 8, s ∉ ({2,3,4} : Finset ℕ) → μ (7,s) = 0) ∨
      (∀ s ∈ range 8, s ∉ ({3,4,5} : Finset ℕ) → μ (7,s) = 0)) : False := by
  obtain ⟨side,h⟩ : ∃ side : Bool, ∀ s ∈ range 8, s ∉ ({2,3,4} : Finset ℕ) →
      CutGrid.flip μ side (7,s) = 0 := by
    rcases hc with h|h
    · exact ⟨false,h⟩
    refine ⟨true,?_⟩
    intro s hs hh
    change μ (7,7-s) = 0
    apply h (7-s) (mem_range.mpr (by omega))
    simp at hh ⊢
    have := mem_range.mp hs
    omega
  have hv := vertical_flip (vertical hf hd ((by decide : 2 ≤ 21).trans hlo) hm hs) hs side
  have hg := Priced.energy_flip hij hf hd ((by decide : 3 ≤ 21).trans hlo) hz hm side
  have hw : FullRows (sectionOrder (CutGrid.flip μ side)) d := by
    intro t ht
    rw [flip_row μ side t (by simp at ht; omega)]
    exact hs t ht
  have hsum : d < 2*CentralSeven.mass (CutGrid.flip μ side) := by
    rw [CentralSeven.mass,flip_row μ side 0 (by decide),flip_row μ side 1 (by decide)]
    exact h01
  rcases le_or_gt 23 d with hl|hl
  · exact CentralSeven.large hw hv h hg hsum hl
  · exact CentralSeven.small hw hv h hg hsum hlo (Nat.le_of_lt_succ hl)

end Erdos699.Peaks.Eight.Quint.Geo
