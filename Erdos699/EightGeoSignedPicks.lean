module

public import Erdos699.EightGeoSignedTwenty
public import Erdos699.EightThirteenRoot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Interpolation on disjoint groups of strong marks

A group of size n gets order b at every point. Raising the r heaviest
orders by one adds exactly r(b+1) conditions and at least r/n of the
group's mass. Keeping the mass integral avoids rounding at each step.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Solo ShortSpan TwentyThree
set_option Elab.async false
set_option maxHeartbeats 2000000

def Pick (w : GridPt → ℕ) (S : Finset GridPt) (c z : ℕ) : Prop :=
  ∃ m : GridPt → ℕ, (∑ p ∈ S, m p * (m p + 1) / 2) ≤ c ∧ z ≤ ∑ p ∈ S, m p * w p

namespace Pick

variable {w : GridPt → ℕ} {S T : Finset GridPt} {c z e u n : ℕ}

theorem flat (w : GridPt → ℕ) (b : ℕ) (hn : S.card = n) :
    Pick w S (n * (b*(b+1)/2)) (b * massOf w S) := by
  refine ⟨fun _ => b,?_,?_⟩
  · simp only [sum_const,smul_eq_mul,hn,le_refl]
  · rw [massOf,mul_sum]

theorem raise (w : GridPt → ℕ) (b r : ℕ) (hn : S.card = n) (hr : r ≤ n) :
    ∃ z, Pick w S (n*(b*(b+1)/2)+r*(b+1)) z ∧ (n*b+r)*massOf w S ≤ n*z := by
  obtain ⟨A,ha,hc,hw⟩ := top_subset w (S:=S) (k:=r) (hr.trans_eq hn.symm)
  let m := fun p => b + if p ∈ A then 1 else 0
  refine ⟨b*massOf w S + massOf w A,⟨m,?_,?_⟩,?_⟩
  · have he (p : GridPt) : m p*(m p+1)/2 = b*(b+1)/2 + if p ∈ A then b+1 else 0 := by
      unfold m
      split
      · rw [show (b+1)*(b+1+1) = b*(b+1)+2*(b+1) by ring]
        omega
      simp
    simp only [he,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,
      sum_const,smul_eq_mul,hn,hc]
    rw [Nat.mul_add r]
  · simp only [m,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum,
      ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,massOf,le_refl]
  rw [hn] at hw
  rw [add_mul,Nat.mul_add n,mul_assoc]
  exact Nat.add_le_add le_rfl hw

theorem join (h : Pick w S c z) (h' : Pick w T e u) (hd : Disjoint S T) :
    Pick w (S ∪ T) (c+e) (z+u) := by
  obtain ⟨m,hc,hz⟩ := h
  obtain ⟨l,he,hu⟩ := h'
  let f := fun p => if p ∈ S then m p else l p
  have eq (g : GridPt → ℕ → ℕ) :
      ∑ p ∈ S ∪ T, g p (f p) = (∑ p ∈ S, g p (m p)) + ∑ p ∈ T, g p (l p) := by
    rw [sum_union hd]
    congr 1
    · exact sum_congr rfl fun p hp => by simp [f,hp]
    apply sum_congr rfl
    intro p hp
    have hn : p ∉ S := fun h => disjoint_left.mp hd h hp
    simp [f,hn]
  refine ⟨f,?_,?_⟩
  · exact (eq (fun _ v => v*(v+1)/2)).trans_le (Nat.add_le_add hc he)
  exact (Nat.add_le_add hz hu).trans_eq (eq (fun p v => v*w p)).symm

theorem fill (h : Pick w S c z) (h' : Pick w (T \ S) e u) (hs : S ⊆ T) :
    Pick w T (c+e) (z+u) := by
  have hh := h.join h' disjoint_sdiff
  rwa [union_sdiff_of_subset hs] at hh

end Pick

structure Split (w : GridPt → ℕ) (F O : Finset GridPt) : Prop where
  total : F.card + O.card = 24
  freeLow : 4000000 ≤ massOf w F + 2000*(24-F.card)+40
  occLow : 1098850 ≤ massOf w O
  cap : ∀ k : ℕ, k ≤ 20 → ∀ {c z : ℕ}, Pick w (F ∪ O) c z →
    c ≤ budget k → z ≤ 1000000*k+12
  apart : Disjoint F O

end Erdos699.Peaks.Eight.Quint.TwentyFour
