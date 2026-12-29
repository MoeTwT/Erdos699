module

public import Erdos699.EightMultiContact
public import Erdos699.EightEscape
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Dimension budget for simultaneous contact outside the leading ideal -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Multi
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1100000

def triangle (k : ℕ) := (k+1)*(k+2)/2

theorem size (k : ℕ) : (indices k).card = triangle k := by
  rw [indices_card]
  suffices h : 2 * (∑ a ∈ range (k+1), (k+1-a)) = (k+1)*(k+2) by
    unfold triangle
    omega
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.mul_add _ _ (k+1+1)]
    rw [Nat.mul_add 2, ih]
    ring

private theorem losses {k m : ℕ} (hm : m ≤ k) :
    (indices k).card ≤ (indices (k-m)).card + (k+1)*m := by
  rw [size,size,triangle,triangle]
  have he : (k+1)*(k+2) + m*(m-1) =
      (k-m+1)*(k-m+2) + 2*((k+1)*m) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one]; ring
  omega

def allowed (b : ℕ) (F : Biv) :=
  indices b \ ((indices (b-F.totalDegree)).image fun e => MonomialOrder.degLex.degree F + e)

theorem excludes {b : ℕ} {F : Biv} {e : Exp2} (he : e ∈ allowed b F) :
    ¬ MonomialOrder.degLex.degree F ≤ e := by
  let m := MonomialOrder.degLex.degree F
  have hm : m 0 + m 1 = F.totalDegree := lead_sum F
  obtain ⟨he',hn⟩ := mem_sdiff.mp he
  have h := mem_indices.mp he'
  intro hi
  apply hn
  refine mem_image.mpr ⟨e-m, mem_indices.mpr ?_,add_tsub_cancel_of_le hi⟩
  have hx : m 0 ≤ e 0 := hi 0
  have hy : m 1 ≤ e 1 := hi 1
  simp only [Finsupp.tsub_apply]
  omega

theorem allowed_card {b : ℕ} {F : Biv} (hb : F.totalDegree ≤ b) :
    (allowed b F).card = triangle b - triangle (b-F.totalDegree) := by
  have hm := lead_sum F
  have inside : ((indices (b-F.totalDegree)).image fun e => MonomialOrder.degLex.degree F + e)
      ⊆ indices b := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    rw [mem_indices] at he ⊢
    simp only [add_apply]
    omega
  rw [allowed,card_sdiff_of_subset inside,card_image_of_injective _ (add_right_injective _),size,size]

/-- Nine surplus columns suffice for a relation of height at most 8,000,000 bits. -/
theorem budget {k b : ℕ} {P : Finset GridPt} {F : Biv} {μ : GridPt → ℕ}
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 59) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * triangle k ≤ 17500)
    (hgap : (k+1)*(∑ p ∈ P, μ p) + 9 ≤ triangle b - triangle (b-F.totalDegree)) :
    (allowed b F).card + ∑ p ∈ P, (indices (k-μ p)).card < 2^15 ∧
    (8000000 + 4050 + 15) * (P.card * (indices k).card) <
      8000000 * ((allowed b F).card + ∑ p ∈ P, (indices (k-μ p)).card) := by
  rw [← size] at hrows
  rw [← allowed_card hb] at hgap
  have h1 := sum_le_sum (s:=P) fun p hp => losses (hm p hp)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h1
  have h2 : ∑ p ∈ P, (indices (k-μ p)).card ≤ P.card * (indices k).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ => card_le_card fun e he => ?_
    exact mem_indices.mpr ((mem_indices.mp he).trans (Nat.sub_le ..))
  have h3 : (allowed b F).card ≤ 1830 := by
    rw [allowed_card hb]
    refine (Nat.sub_le _ _).trans ?_
    exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
      (Nat.add_le_add_right hb' 2))
  omega

end Erdos699.Peaks.Eight.Quint.Multi
