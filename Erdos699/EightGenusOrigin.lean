module

public import Erdos699.EightGenusDual
public import Erdos699.EightContactIntersection
import Mathlib.Tactic.Ring

/-! # A single support price for the large origin orders

Give each point price 6, raising it to 16 at the origin and 8 in
row three. Paying 12 per point in the support leaves a correction
of 60 at the origin and 8 at each of the four positions in row three.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 2300000

theorem grid_sum {A : Type*} [AddCommMonoid A] (f : GridPt → A) :
    (∑ p ∈ triangleGrid, f p) = ∑ t ∈ range 8, ∑ i ∈ range (t+1), f (t,i) := by
  rw [triangleGrid,sum_image,sum_sigma]
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h₁ : a = c := congrArg Prod.fst he
  have h₂ : b = d := congrArg Prod.snd he
  rw [h₁,h₂]

theorem row_price {μ : GridPt → ℕ} (a : ℕ → ℤ) {g G N : ℕ} (hg : 0 < g) (t : ℕ)
    (hG : (∑ p ∈ triangleGrid, μ p * (μ p-1)) ≤ G)
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ N) :
    (∑ i ∈ range 8, a i * sectionOrder μ i) ≤ (g:ℤ)*G + (t:ℤ)*N -
      ∑ i ∈ range 8, ((i:ℤ)+1)*floorCost g t (-a i) := by
  have h := price_bound triangleGrid μ (fun p => a p.1) hg t hG hN
  rw [grid_sum,grid_sum] at h
  simp only [← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,
    Nat.cast_one,sectionOrder] at h ⊢
  exact h

theorem origin_price {μ : GridPt → ℕ} {G N : ℕ}
    (hG : (∑ p ∈ triangleGrid, μ p * (μ p-1)) ≤ G)
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ N) :
    6*(∑ p ∈ triangleGrid, μ p) + 10*sectionOrder μ 0 + 2*sectionOrder μ 3 ≤
      G + 12*N + 92 := by
  let a : ℕ → ℤ := fun i => if i = 0 then 16 else if i = 3 then 8 else 6
  have hc : (∑ i ∈ range 8, ((i:ℤ)+1)*floorCost 1 12 (-a i)) = -92 := by
    unfold a
    decide +kernel
  have h := row_price a (by decide : 0 < 1) 12 hG hN
  rw [hc] at h
  have hu : (∑ p ∈ triangleGrid, μ p) = ∑ i ∈ range 8, sectionOrder μ i := grid_sum μ
  rw [hu]
  simp [sum_range_succ,a] at h ⊢
  omega

theorem small_origin {μ : GridPt → ℕ} {d : ℕ}
    (hd : d = 18 ∨ d = 19 ∨ d = 20)
    (hG : (∑ p ∈ triangleGrid, μ p * (μ p-1)) ≤ (d-1)*(d-2))
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25)
    (h3 : sectionOrder μ 3 = d) (ht : 5*d+2 ≤ ∑ p ∈ triangleGrid, μ p)
    (ht' : d = 20 → 5*d+3 ≤ ∑ p ∈ triangleGrid, μ p) :
    sectionOrder μ 0 ≤ 7 := by
  have h := origin_price hG hN
  rcases hd with rfl|rfl|rfl <;> omega

theorem large_origin_excluded {μ : GridPt → ℕ} {d : ℕ}
    (hG : (∑ p ∈ triangleGrid, μ p * (μ p-1)) ≤ (d-1)*(d-2))
    (hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 25)
    (hfree : ∀ i ∈ ({3,4,6,7} : Finset ℕ), sectionOrder μ i = d)
    (h0 : 8 ≤ sectionOrder μ 0)
    (hv : (d = 18 ∧ 7 ≤ sectionOrder μ 5 ∧ 3 ≤ sectionOrder μ 1 ∧ 3 ≤ sectionOrder μ 2) ∨
      (d = 19 ∧ 6 ≤ sectionOrder μ 5 ∧ 4 ≤ sectionOrder μ 1 ∧ 3 ≤ sectionOrder μ 2) ∨
      (d = 20 ∧ 7 ≤ sectionOrder μ 5 ∧ 4 ≤ sectionOrder μ 1 ∧ 4 ≤ sectionOrder μ 2)) :
    False := by
  have h3 := hfree 3 (by decide)
  have h4 := hfree 4 (by decide)
  have h6 := hfree 6 (by decide)
  have h7 := hfree 7 (by decide)
  have hu : (∑ p ∈ triangleGrid, μ p) = ∑ i ∈ range 8, sectionOrder μ i := grid_sum μ
  simp only [sum_range_succ,sum_range_zero] at hu
  have hu' := small_origin (by omega) hG hN h3 (by omega) (by omega)
  omega

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
