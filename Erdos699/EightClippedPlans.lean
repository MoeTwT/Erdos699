module

public import Erdos699.EightActiveTwentyFive
public import Erdos699.EightClippedGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Projected orders across several degree twenty-nine interpolations

Each interpolation pays for its own conditions. The sum of all orders
must cover the plan on the strong support. The clipped scores bound
the contribution of each omitted condition.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset Nine Solo ShortSpan TwentyThree Geo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

abbrev Mask := ℕ → Finset ℕ

def Plan.fee (w : Plan) (U : Mask) :=
  ∑ t ∈ range 8, ∑ s ∈ range (t+1) \ U t, w.order (t,s)

def Plan.target29 (w : Plan) (h L : ℕ) :=
  (∑ i ∈ range 8, w.r i * 999990) -
    (29000136*h + 2000*L + (∑ i ∈ range 8, w.a i)*1000002 +
      (∑ i ∈ range 8, w.b i)*1000002)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)
include hij hj hbad hr hc

private theorem combined29 (ms : List (GridPt → ℕ))
    (ht : ∀ m ∈ ms, (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 460) :
    (∑ p ∈ points n j, (ms.map fun m => m p).sum * score n j p) ≤
      29000136*ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨h₀,h₁⟩ := List.forall_mem_cons.mp ht
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,List.length_cons]
    have h := High.cap29_at_25 hij hj hbad hr hc m h₀
    have h' := ih h₁
    omega

omit hc hr in
theorem strong_sub_grid {t : ℕ} (ht : t < 8) : strongMarks n j t ⊆ range (t+1) := by
  intro s hs
  exact mem_range.mpr (Nat.lt_succ_of_le
    (Quartic025.mark_le hij hj hbad ht (mem_filter.mp hs).1))

omit hij hj hbad hr hc in
theorem plan_points_sum (n j : ℕ) (f : GridPt → ℕ) :
    (∑ p ∈ points n j, f p) = ∑ t ∈ range 8, ∑ s ∈ strongMarks n j t, f (t,s) := by
  rw [points,sum_image,sum_sigma]
  rintro ⟨t,s⟩ _ ⟨u,r⟩ _ h
  have h1 : t = u := congrArg Prod.fst h
  have h2 : s = r := congrArg Prod.snd h
  rw [h1,h2]

theorem blended29 (w : Plan) (ms : List (GridPt → ℕ))
    (ht : ∀ m ∈ ms, (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 460)
    (hcov : ∀ p ∈ points n j, w.order p ≤ (ms.map fun m => m p).sum)
    {L : ℕ} (hfee : w.fee (strongMarks n j) ≤ L) :
    w.target29 ms.length L ≤ w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
  have hs : (∑ p ∈ points n j, w.order p * score n j p) ≤ 29000136*ms.length :=
    (sum_le_sum fun p hp => Nat.mul_le_mul_right _ (hcov p hp)).trans
      (combined29 hij hj hbad hr hc ms ht)
  have hw : (∑ p ∈ triangleGrid, w.order p * W n j p.1 p.2) ≤
      29000136*ms.length + 2000*L := by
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
       29000136*ms.length + 2000*L +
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
  unfold Plan.target29
  exact Nat.sub_le_iff_le_add.mpr (hm.trans (Nat.add_le_add_left hh _))

theorem single29 (w : Plan)
    (ht : (∑ p ∈ points n j, w.order p * (w.order p + 1) / 2) ≤ 460)
    {L : ℕ} (hfee : w.fee (strongMarks n j) ≤ L) :
    w.target29 1 L ≤ w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
  exact blended29 hij hj hbad hr hc w [w.order] (by simpa using ht) (by simp) hfee

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
