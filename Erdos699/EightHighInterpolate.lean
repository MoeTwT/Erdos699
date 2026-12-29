module

public import Erdos699.EightHighOrders
public import Erdos699.EightGeoIntegral
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ClearExcept

/-! # Lower bounds for the weight on any prescribed number of points

The points are separated by a threshold q.  On either side of the threshold
one either fills the requested subset from the better part, or takes that part
in full.  This gives an integral improvement on taking the average.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1200000

def lower (q T B c m : ℕ) : ℕ :=
  if m = c then B
  else if m < c then min ((q+2)*m) (B - (q+1)*(c-m))
  else min (T - (q-1)*(24-m)) (B + q*(m-c))

variable {P Q : Finset GridPt} {μ : GridPt → ℕ} {q T B c m : ℕ}

theorem subset_lower
    (hp : P.card = 24) (hq : Q ⊆ P) (hc : Q.card = c)
    (hh : ∀ p ∈ Q, q < μ p) (hl : ∀ p ∈ P \ Q, μ p ≤ q)
    (ht : T ≤ ∑ p ∈ P, μ p) (hb : B ≤ ∑ p ∈ Q, μ p) (hm : m ≤ 24) :
    ∃ A ⊆ P, A.card = m ∧ lower q T B c m ≤ ∑ p ∈ A, μ p := by
  by_cases he : m = c
  · exact ⟨Q,hq,hc.trans he.symm,by simpa [lower,he]⟩
  by_cases hmc : m < c
  · let X := Q.filter fun p => q+2 ≤ μ p
    have hx : X ⊆ Q := filter_subset _ _
    rw [lower,ite_eq_right he,ite_eq_left hmc]
    by_cases h : m ≤ X.card
    · obtain ⟨A,ha,hm'⟩ := exists_subset_card_eq h
      refine ⟨A,ha.trans (hx.trans hq),hm',le_trans (min_le_left _ _) ?_⟩
      have hs : ∑ _p ∈ A, (q+2) ≤ ∑ p ∈ A, μ p :=
        sum_le_sum fun p h => (mem_filter.mp (ha h)).2
      rwa [sum_const,smul_eq_mul,hm',Nat.mul_comm] at hs
    obtain ⟨A,hxa,ha,hm'⟩ := exists_subsuperset_card_eq hx
      (Nat.le_of_not_ge h) (by omega : m ≤ Q.card)
    have hs : ∑ p ∈ Q \ A, μ p ≤ ∑ _p ∈ Q \ A, (q+1) := by
      apply sum_le_sum
      intro p hp'
      obtain ⟨hp',hn⟩ := mem_sdiff.mp hp'
      exact Nat.le_of_not_gt fun ht => hn (hxa (mem_filter.mpr ⟨hp',ht⟩))
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset ha,hc,hm',Nat.mul_comm] at hs
    refine ⟨A,ha.trans hq,hm',le_trans (min_le_right _ _) ?_⟩
    have := sum_sdiff (f:=μ) ha
    omega
  let X := P.filter fun p => q ≤ μ p
  have hx : X ⊆ P := filter_subset _ _
  have hqx : Q ⊆ X := fun p hp' => mem_filter.mpr ⟨hq hp',(hh p hp').le⟩
  rw [lower,ite_eq_right he,ite_eq_right hmc]
  by_cases h : m ≤ X.card
  · obtain ⟨A,hqa,ha,hm'⟩ := exists_subsuperset_card_eq hqx
      (by omega : Q.card ≤ m) h
    have hs : ∑ _p ∈ A \ Q, q ≤ ∑ p ∈ A \ Q, μ p :=
      sum_le_sum fun p h => (mem_filter.mp (ha (mem_sdiff.mp h).1)).2
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset hqa,hc,hm',Nat.mul_comm] at hs
    refine ⟨A,ha.trans hx,hm',le_trans (min_le_right _ _) ?_⟩
    have := sum_sdiff (f:=μ) hqa
    omega
  obtain ⟨A,hxa,ha,hm'⟩ := exists_subsuperset_card_eq hx
    (Nat.le_of_not_ge h) (by omega : m ≤ P.card)
  have hs : ∑ p ∈ P \ A, μ p ≤ ∑ _p ∈ P \ A, (q-1) := by
    apply sum_le_sum
    intro p hp'
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp'
    have hlo := hl p (mem_sdiff.mpr ⟨hp',fun h => hn (hxa (hqx h))⟩)
    have : ¬ q ≤ μ p := fun ht => hn (hxa (mem_filter.mpr ⟨hp',ht⟩))
    omega
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset ha,hp,hm',Nat.mul_comm] at hs
  refine ⟨A,ha,hm',le_trans (min_le_left _ _) ?_⟩
  have := sum_sdiff (f:=μ) ha
  omega

def cost : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, m :: ms => (i+1)*m + cost (i+1) ms

def gain (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms => f m + gain f ms

theorem interpolate {f : ℕ → ℕ}
    (h : ∀ m ≤ 24, ∃ A ⊆ P, A.card = m ∧ f m ≤ ∑ p ∈ A, μ p)
    (ms : List ℕ) (hu : ∀ m ∈ ms, m ≤ 24)
    (i : ℕ) (k : GridPt → ℕ) (hi : ∀ p, k p ≤ i) :
    ∃ u : GridPt → ℕ,
      (∑ p ∈ P, u p * (u p+1) / 2) ≤ (∑ p ∈ P, k p * (k p+1) / 2) + cost i ms ∧
      (∑ p ∈ P, μ p * k p) + gain f ms ≤ ∑ p ∈ P, μ p * u p := by
  induction ms generalizing i k with
  | nil => exact ⟨k,by simp [cost],by simp [gain]⟩
  | cons m ms ih =>
    obtain ⟨A,ha,hc,hf⟩ := h m (hu _ List.mem_cons_self)
    let g := fun p => k p + (if p ∈ A then 1 else 0)
    have hg (p) : g p ≤ i+1 := by unfold g; split <;> have := hi p <;> omega
    obtain ⟨u,hu₁,hu₂⟩ := ih (fun a h => hu a (List.mem_cons_of_mem _ h)) (i+1) g hg
    refine ⟨u,le_trans hu₁ ?_,le_trans ?_ hu₂⟩
    · have hle (p) : g p * (g p+1)/2 ≤ k p * (k p+1)/2 + (if p ∈ A then i+1 else 0) := by
        unfold g
        by_cases h : p ∈ A
        · rw [ite_eq_left h,ite_eq_left h,show (k p+1)*(k p+1+1) = k p*(k p+1) + 2*(k p+1) by ring]
          have := hi p
          omega
        simp [h]
      have hs := sum_le_sum (s:=P) fun p _ => hle p
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,
        sum_const,smul_eq_mul,hc,Nat.mul_comm m] at hs
      rw [cost,← add_assoc]
      exact Nat.add_le_add_right hs _
    · simp only [g,Nat.mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
        ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,gain,← add_assoc]
      exact Nat.add_le_add_right (Nat.add_le_add_left hf _) _

end Erdos699.Peaks.Eight.Quint.Geo.High
