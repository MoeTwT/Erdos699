module

public import Erdos699.EightProjectedRows
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneous reductions on the two families of parallel lines

Given row orders r and two sets of line orders a and b, impose
max(0,r(t)-a(s)-b(t-s)) derivatives at the point (t,s). Subtracting
these two families costs at most the sum of their orders in the
lower bound for the weighted score.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025
open TwentyThree TwentyFour TwentyFour.Axis
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

def band (u : ℕ) (U : Finset ℕ) (t : ℕ) := if t = u then U else range (t+1)

def cloud (u : ℕ) (U : Finset ℕ) : Finset GridPt :=
  ((range 8).sigma (band u U)).image fun p => (p.1,p.2)

theorem cloud_sum (u : ℕ) (U : Finset ℕ) (f : GridPt → ℕ) :
    ∑ p ∈ cloud u U, f p = ∑ t ∈ range 8, ∑ s ∈ band u U t, f (t,s) := by
  rw [cloud,sum_image,sum_sigma]
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
  have h₁ : a = c := congrArg Prod.fst he
  have h₂ : b = d := congrArg Prod.snd he
  rw [h₁,h₂]

def loss (x : Quad) : ℕ → ℕ
  | 0 => x.c
  | 1 => x.b
  | 2 => x.d
  | 5 => x.a
  | _ => 0

def base (u k t : ℕ) := 999990 - (if t = u then 2000*(t+1-k) else 0)

structure Plan where
  row : List ℕ
  left : List ℕ
  right : List ℕ

def Plan.r (w : Plan) (i : ℕ) := w.row.getD i 0
def Plan.a (w : Plan) (i : ℕ) := w.left.getD i 0
def Plan.b (w : Plan) (i : ℕ) := w.right.getD i 0

def Plan.order (w : Plan) (p : GridPt) :=
  w.r p.1 - (w.a p.2 + w.b (p.1-p.2))

def Plan.cost (w : Plan) (u : ℕ) (U : Finset ℕ) :=
  ∑ t ∈ range 8, ∑ s ∈ band u U t,
    w.order (t,s) * (w.order (t,s) + 1) / 2

def Plan.need (w : Plan) (u k : ℕ) :=
  (∑ i ∈ range 8, w.r i * base u k i) -
    (17000012 + (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem band_mass {u t : ℕ} (hu : u ∈ frees) (ht : t < 8) :
    base u (strongMarks n j u).card t ≤ loss (levels n) t +
      ∑ s ∈ band u (strongMarks n j u) t, score n j (t,s) := by
  by_cases he : t = u
  · subst t
    have h := row_low hij hj hbad (Or.inr (Or.inl hr)) hu
    rw [rowPoints_sum,rowPoints_card] at h
    rw [base,band,ite_eq_left rfl,ite_eq_left rfl]
    omega
  rw [base,band,ite_eq_right he,ite_eq_right he,Nat.sub_zero]
  by_cases hf : t ∈ frees
  · exact (free_full hij hj hbad hr hf).trans (Nat.le_add_left _ _)
  have hs := slot_pack hij hj hbad
  rw [hr] at hs
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5 := by
    simp only [frees,mem_insert,mem_singleton] at hf
    omega
  rcases h with rfl|rfl|rfl|rfl
  · exact occupied_full hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
  · exact occupied_full hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hs)
  · exact occupied_full hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hs)
  · exact occupied_full hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hs)

theorem side_cap {S : Finset GridPt} (hb : ∀ p ∈ S, p.1 < 8 ∧ p.2 ≤ p.1)
    (side : Bool) (v : ℕ → ℕ) :
    (∑ p ∈ S, v (proj side p) * score n j p) ≤ (∑ i ∈ range 8, v i) * 1000002 := by
  have h := sum_le_sum (s:=range 8) fun i hi =>
    Nat.mul_le_mul_left (v i) (axis_full hij hj hbad hr hb side i (mem_range.mp hi))
  unfold massOf charge at h
  simp only [mul_sum] at h
  rw [sum_comm,← sum_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro p hp
  obtain ⟨ht,hs⟩ := hb p hp
  have hpi : proj side p ∈ range 8 := by rw [mem_range,proj];split <;> omega
  rw [sum_eq_single_of_mem (proj side p) hpi]
  · rw [ite_eq_left rfl]
  intro i _ hi
  rw [ite_eq_right (Ne.symm hi),mul_zero]

omit hr in
theorem grid_bounds {u : ℕ} (hu : u ∈ frees) :
    ∀ p ∈ cloud u (strongMarks n j u), p.1 < 8 ∧ p.2 ≤ p.1 := by
  intro p hp
  obtain ⟨⟨t,s⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨ht,hs⟩ := mem_sigma.mp h
  change t < 8 ∧ s ≤ t
  change s ∈ band u (strongMarks n j u) t at hs
  refine ⟨mem_range.mp ht,?_⟩
  by_cases he : t = u
  · rw [band,ite_eq_left he] at hs
    have hu' : u < 8 := by simp [frees] at hu; omega
    exact he.symm ▸ mark_le hij hj hbad hu' (mem_filter.mp hs).1
  rw [band,ite_eq_right he,mem_range] at hs
  omega

theorem plan_bound {u : ℕ} {U : Finset ℕ} (hu : u ∈ frees)
    (he : strongMarks n j u = U) (w : Plan) (hc : w.cost u U ≤ 169) :
    w.need u U.card ≤ w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
  subst U
  let S := cloud u (strongMarks n j u)
  have hb := grid_bounds hij hj hbad hu
  have hg (p) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨ht,hs⟩ := hb p hp
    omega
  have h₁ := side_cap hij hj hbad hr hb false w.a
  have h₂ := side_cap hij hj hbad hr hb true w.b
  have h₃ := score_full hij hj hbad hr hg (le_refl 17) w.order (by
    unfold S
    rw [cloud_sum]
    exact hc)
  have hh : (∑ p ∈ S, w.r p.1 * score n j p) ≤
      17000012 + (∑ i ∈ range 8, w.a i)*1000002 + (∑ i ∈ range 8, w.b i)*1000002 := by
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add h₃ h₁) h₂)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← Nat.add_mul,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    simp only [Plan.order,proj,Bool.false_eq_true,ite_false,ite_true]
    omega
  have hm := sum_le_sum (s:=range 8) fun i hi =>
    Nat.mul_le_mul_left (w.r i) (band_mass hij hj hbad hr hu (mem_range.mp hi))
  simp only [Nat.mul_add,sum_add_distrib,mul_sum] at hm
  unfold S at hh
  rw [cloud_sum] at hh
  have hl : (∑ i ∈ range 8, w.r i * loss (levels n) i) =
      w.r 5*(levels n).a + w.r 1*(levels n).b +
      w.r 0*(levels n).c + w.r 2*(levels n).d := by
    simp only [sum_range_succ,sum_range_zero,zero_add,loss,mul_zero,add_zero]
    omega
  rw [← hl]
  unfold Plan.need
  exact Nat.sub_le_iff_le_add.mpr (hm.trans (Nat.add_le_add_left hh _))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
