module

public import Erdos699.EightProjectedCenter
public import Erdos699.EightCentralPeak
public import Erdos699.EightGenusOrigin
import all Erdos699.EightSoloLoss
import all Erdos699.EightSoloPrimeStrongHeavy
import all Erdos699.EightMoreSingle
import all Erdos699.Eight025FullCaps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An interpolation score for the central triple on row six

Apply the two line discounts also to weak positions. In row six this
reduces their combined omitted order from 52 to 32. The resulting
conditions cost 460 and force an equation of degree at most 29.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Six
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025
open TwentyThree Geo
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 1000000000

def w : Plan := ⟨[18,14,12,15,12,6,13,7],[6,4,4,2],[6,4,4,2]⟩

def outside (p : GridPt) : Prop :=
  p.1 = 6 ∧ p.2 ∉ ({2,3,4} : Finset ℕ)

instance (p : GridPt) : Decidable (outside p) := by
  unfold outside
  infer_instance

def jet (p : GridPt) := if outside p then 0 else w.order p

private def clip (n j : ℕ) (p : GridPt) :=
  if outside p then min 2000 (score n j p) else score n j p

theorem fees : (∑ p ∈ triangleGrid, jet p * (jet p + 1) / 2) ≤ 460 := by
  rw [Cut.Price.grid_sum]
  decide +kernel

private theorem removed : (∑ p ∈ triangleGrid, (w.order p - jet p)*2000) = 64000 := by
  rw [Cut.Price.grid_sum]
  decide +kernel

private theorem cell (n j : ℕ) (p : GridPt) :
    w.r p.1 * clip n j p ≤ jet p * score n j p + (w.order p - jet p)*2000 +
      w.a p.2*score n j p + w.b (p.1-p.2)*score n j p := by
  have ha : w.r p.1 ≤ w.order p + w.a p.2 + w.b (p.1-p.2) := by
    unfold Plan.order
    omega
  have hb : clip n j p ≤ score n j p := by
    unfold clip
    split
    · exact min_le_right _ _
    exact le_rfl
  apply (Nat.mul_le_mul_right (clip n j p) ha).trans
  rw [add_mul,add_mul]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ hb)
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ hb)
  by_cases h : outside p
  · simp only [clip,jet,ite_eq_left h,zero_mul,zero_add,Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)
  simp only [clip,jet,ite_eq_right h,Nat.sub_self,zero_mul,add_zero,le_refl]

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (he : strongMarks n j 6 = {2,3,4})
include hij hj hbad hr he

private theorem clipped_six :
    999990 ≤ ∑ s ∈ range 7, clip n j (6,s) := by
  have hpl : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  let g := fun s => Nat.gcd (n-6) (j-s)
  let P := ∏ s ∈ marks n j 6, g s
  have hp : 0 < P := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-6 ∣ 420*P := by
    apply row_pay hij hj hbad (by decide) (free hpl (by decide))
    intro p hp s _ hs
    exact dvd_prod_of_mem g (show s ∈ marks n j 6 from mem_image.mpr ⟨p,hp,hs⟩)
  have ha : n ≤ 840*P := by
    have := Nat.le_of_dvd (Nat.mul_pos (by decide) hp) hd
    omega
  have hP : n^999999 < P^1000000 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [← pow_succ']
    apply (Nat.pow_le_pow_left ha 1000000).trans_lt
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right
      (Solo.small (by decide) (by decide : 840 ≤ 2^10) (large hij hj hbad)) (pow_pos hp _)
  have hs : marks n j 6 ⊆ range 7 := fun _ hm =>
    mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad (by decide : 6 < 8) hm))
  have hc : (marks n j 6).card ≤ 7 := (card_le_card hs).trans (card_range _).le
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun s => clip n j (6,s)) hs
    (fun _ _ _ => Nat.zero_le _)
  have hu : P^1000000 ≤ n^((∑ s ∈ range 7, clip n j (6,s)) + 7) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.add_le_add hm hc))
    rw [show (marks n j 6).card = ∑ _s ∈ marks n j 6, 1 by simp,
      ← sum_add_distrib,← prod_pow_eq_pow_sum]
    unfold P
    rw [← prod_pow]
    refine prod_le_prod fun s h => ?_
    have hg : g s ^ 1000000 ≤ n^(score n j (6,s)+1) :=
      (Nat.lt_pow_succ_log_self (by omega : 1 < n) _).le
    by_cases h' : outside (6,s)
    · have hleft : g s ^ 1000000 ≤ n^1997 := by
        by_contra! hgt
        apply h'.2
        rw [← he]
        exact mem_filter.mpr ⟨h,hgt⟩
      rw [clip,ite_eq_left h']
      rcases le_total 2000 (score n j (6,s)) with hl|hl
      · rw [min_eq_left hl]
        exact hleft.trans (Nat.pow_le_pow_right (by omega) (by decide))
      rw [min_eq_right hl]
      exact hg
    rw [clip,ite_eq_right h']
    exact hg
  have hh := (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp (hP.trans_le hu)
  clear * - hh
  omega

private theorem rows {t : ℕ} (ht : t < 8) :
    999990 ≤ loss (levels n) t + ∑ s ∈ range (t+1), clip n j (t,s) := by
  by_cases h : t = 6
  · subst t
    exact (clipped_six hij hj hbad hr he).trans (Nat.le_add_left _ _)
  have hl := band_mass hij hj hbad hr (by decide : 6 ∈ frees) ht
  simpa only [base,band,clip,outside,h,false_and,ite_false,Nat.sub_zero] using hl

theorem high : 29000136 < ∑ p ∈ triangleGrid, jet p * score n j p := by
  have hg : ∀ p ∈ triangleGrid, p.1 < 8 ∧ p.2 ≤ p.1 := by
    intro p hp
    obtain ⟨⟨t,s⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp h
    exact ⟨mem_range.mp ht,Nat.le_of_lt_succ (mem_range.mp hs)⟩
  have h₁ := side_cap hij hj hbad hr hg false w.a
  have h₂ := side_cap hij hj hbad hr hg true w.b
  have h₃ := sum_le_sum (s:=triangleGrid) fun p _ => cell n j p
  simp only [sum_add_distrib,removed] at h₃
  simp only [TwentyFour.Axis.proj,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  have hh := h₃.trans (Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂)
  have hm := sum_le_sum (s:=range 8) fun t ht =>
    Nat.mul_le_mul_left (w.r t) (rows hij hj hbad hr he (mem_range.mp ht))
  simp only [Nat.mul_add,sum_add_distrib,mul_sum] at hm
  rw [Cut.Price.grid_sum (fun p => w.r p.1 * clip n j p)] at hh
  have h₄ := hm.trans (Nat.add_le_add_left hh _)
  have hl : (∑ i ∈ range 8, w.r i * loss (levels n) i) =
      Quad.dot ⟨6,14,18,12⟩ (levels n) := by
    simp only [sum_range_succ,sum_range_zero,zero_add,loss,mul_zero,add_zero]
    change (18*(levels n).c + 14*(levels n).b + 12*(levels n).d + 6*(levels n).a) = _
    change _ = 6*(levels n).a + 14*(levels n).b + 18*(levels n).c + 12*(levels n).d
    clear * -
    omega
  rw [hl] at h₄
  have hmax := PeakBoundary.six_peak hij hj hbad hr
  change 96999030 ≤ Quad.dot ⟨6,14,18,12⟩ (levels n) +
    ((∑ p ∈ triangleGrid, jet p * score n j p) + 64000 + 16000032 + 16000032) at h₄
  clear * - hmax h₄
  omega

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Six
