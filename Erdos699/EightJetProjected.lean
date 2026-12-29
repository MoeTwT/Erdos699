module

public import Erdos699.EightClippedPlans
public import Erdos699.EightClippedGrid
public import Erdos699.EightJetCut

/-! # Projected score inequalities for a specified list of interpolation sites -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Nine Solo ShortSpan TwentyThree Geo Slots JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def Plan.demand (w : Plan) (B L : ℕ) :=
  (∑ i ∈ range 8, w.r i * 999990) -
    (B + 2000*L + (∑ i ∈ range 8, w.a i)*1000002 +
      (∑ i ∈ range 8, w.b i)*1000002)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem projected_cap (w : Plan) {B L : ℕ}
    (hs : (∑ p ∈ points n j, w.order p * score n j p) ≤ B)
    (hfee : w.fee (strongMarks n j) ≤ L) :
    w.demand B L ≤ Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ (levels n) := by
  unfold Quad.dot
  have hw : (∑ p ∈ triangleGrid, w.order p * W n j p.1 p.2) ≤
      B + 2000*L := by
    refine le_trans ?_ (Nat.add_le_add hs (Nat.mul_le_mul_left 2000 hfee))
    rw [Cut.Price.grid_sum,plan_points_sum,Plan.fee,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t hₜ => ?_
    have hsub := strong_sub_grid hij hj hbad (mem_range.mp hₜ)
    rw [← sum_sdiff (f:=fun s => w.order (t,s) * W n j t s) hsub,add_comm,mul_sum]
    refine Nat.add_le_add ?_ (sum_le_sum fun s hₛ => ?_)
    · exact (sum_congr rfl fun s hₛ => congrArg (w.order (t,s) * ·) (W_eq hₛ)).le
    rw [mul_comm 2000]
    exact Nat.mul_le_mul_left _ (W_weak hij hj (mem_range.mp hₜ) (mem_sdiff.mp hₛ).2)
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

def Plan.fitsSites (w : Plan) (U : Mask) (S : Sites) :=
  S.Nodup ∧ ∀ t ∈ range 8, ∀ s ∈ U t, (t,s,w.order (t,s)) ∈ S

instance (w : Plan) (U : Mask) (S : Sites) : Decidable (w.fitsSites U S) := by
  unfold Plan.fitsSites
  infer_instance

theorem sites_cap (w : Plan) (U : Mask) (S : Sites) {B : ℕ}
    (hm : ∀ t < 8, strongMarks n j t = U t)
    (hf : w.fitsSites U S)
    (hs : (S.map fun u => u.2.2 * score n j (u.1,u.2.1)).sum ≤ B) :
    w.demand B (w.fee U) ≤ Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ (levels n) := by
  apply projected_cap hij hj hbad hr
  · rw [← List.sum_toFinset _ hf.1] at hs
    let f (p : GridPt) := (p.1,p.2,w.order p)
    have hi : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨u,v⟩ h
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    have hsub : (points n j).image f ⊆ S.toFinset := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨⟨t,s⟩,he,rfl⟩ := mem_image.mp hp
      obtain ⟨ht,hv⟩ := mem_sigma.mp he
      apply List.mem_toFinset.mpr
      apply hf.2 _ ht
      rw [← hm _ (mem_range.mp ht)]
      exact hv
    have hl := (sum_le_sum_of_subset hsub).trans hs
    rw [sum_image hi.injOn] at hl
    exact hl
  unfold Plan.fee
  refine le_of_eq (sum_congr rfl ?_)
  intro t ht
  rw [hm _ (mem_range.mp ht)]

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
