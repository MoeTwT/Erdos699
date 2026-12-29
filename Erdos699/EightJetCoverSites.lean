module

public import Erdos699.EightJetProjected

/-!
# A projection using any mask containing the strong marks

The interpolation may include weak sites. Only sites left out of the
chosen mask incur a loss. The argument does not assume a count of marks.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Nine Solo ShortSpan TwentyThree Geo Slots JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem grid_cap (w : Plan) {B L : ℕ}
    (hw : (∑ p ∈ triangleGrid, w.order p * W n j p.1 p.2) ≤ B + 2000*L) :
    w.demand B L ≤ Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ (levels n) := by
  unfold Quad.dot
  have hg : ∀ p ∈ triangleGrid, p.1 < 8 ∧ p.2 ≤ p.1 := by
    intro p hp
    obtain ⟨⟨t,s⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp h
    exact ⟨mem_range.mp ht,Nat.le_of_lt_succ (mem_range.mp hs)⟩
  have h₁ := side_cap hij hj hbad hr hg false w.a
  have h₂ := side_cap hij hj hbad hr hg true w.b
  have hh : (∑ p ∈ triangleGrid, w.r p.1 * W n j p.1 p.2) ≤
       B + 2000*L +
        (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002 := by
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add hw h₁) h₂)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have ha : w.r p.1 ≤ w.order p + w.a p.2 + w.b (p.1-p.2) := by
      unfold Plan.order
      omega
    refine (Nat.mul_le_mul_right _ ha).trans ?_
    rw [add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (W_le _ _ _ _)) _)
      (Nat.mul_le_mul_left _ (W_le _ _ _ _))
  have hm := sum_le_sum (s:=range 8) fun t ht =>
    Nat.mul_le_mul_left (w.r t) (W_lower hij hj hbad hr (mem_range.mp ht))
  simp only [Nat.mul_add,sum_add_distrib,mul_sum] at hm
  rw [Cut.Price.grid_sum] at hh
  have hl : (∑ i ∈ range 8, w.r i * loss (levels n) i) =
      w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
    simp only [sum_range_succ,sum_range_zero,zero_add,loss,mul_zero,add_zero]
    clear * -
    omega
  rw [← hl]
  unfold Plan.demand
  exact Nat.sub_le_iff_le_add.mpr (hm.trans (Nat.add_le_add_left hh _))

theorem cover_sites (w : Plan) (U : Mask) (S : Sites) {B : ℕ}
    (hu : ∀ t < 8, U t ⊆ range (t+1))
    (hm : ∀ t < 8, strongMarks n j t ⊆ U t)
    (hf : w.fitsSites U S)
    (hs : (S.map fun u => u.2.2 * score n j (u.1,u.2.1)).sum ≤ B) :
    w.demand B (w.fee U) ≤ Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ (levels n) := by
  rw [← List.sum_toFinset _ hf.1] at hs
  let f (p : Σ _ : ℕ, ℕ) := (p.1,p.2,w.order (p.1,p.2))
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,_⟩ := h
    rfl
  have hsub : ((range 8).sigma U).image f ⊆ S.toFinset := by
    intro r hr
    obtain ⟨⟨t,s⟩,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨ht,hv⟩ := mem_sigma.mp hp
    exact List.mem_toFinset.mpr (hf.2 t ht s hv)
  have hpart : (∑ t ∈ range 8, ∑ s ∈ U t, w.order (t,s) * W n j t s) ≤ B := by
    have hl := (sum_le_sum_of_subset hsub).trans hs
    rw [sum_image hi.injOn, sum_sigma] at hl
    refine le_trans ?_ hl
    exact sum_le_sum fun t _ => sum_le_sum fun s _ => Nat.mul_le_mul_left _ (W_le _ _ _ _)
  apply grid_cap hij hj hbad hr
  refine le_trans ?_ (Nat.add_le_add hpart (Nat.le_refl _))
  rw [Cut.Price.grid_sum, Plan.fee, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  rw [← sum_sdiff (f:=fun s => w.order (t,s)*W n j t s) (hu t (mem_range.mp ht)),
    add_comm, mul_sum]
  refine Nat.add_le_add le_rfl (sum_le_sum fun s hs => ?_)
  rw [mul_comm 2000]
  apply Nat.mul_le_mul_left
  exact W_weak hij hj (mem_range.mp ht) (fun he => (mem_sdiff.mp hs).2 (hm t (mem_range.mp ht) he))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
