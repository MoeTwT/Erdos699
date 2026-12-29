module

public import Erdos699.EightCenteredSystem
public import Erdos699.EightTwentyThreeRoot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-! # Three small interpolation systems for twenty-three marks

No ordering of the marks is needed. The two chosen subsets may overlap,
since the overlap costs at most one extra condition on the smaller set.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open MvPolynomial Finset Solo ShortSpan

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1700000

abbrev score (n j : ℕ) (p : GridPt) :=
  Nat.log n ((Nat.gcd (n-p.1) (j-p.2))^1000000)

def Root13 (n j : ℕ) := ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ 13 ∧
  (∀ d, (F.coeff d).natAbs ≤ 2^2700) ∧ eval ![(n:ℤ),(j:ℤ)] F = 0

structure Caps (S : Finset GridPt) (w : GridPt → ℕ) : Prop where
  first : ∀ A ⊆ S, A.card ≤ 7 →
    2*(∑ p ∈ S, w p) + (∑ p ∈ A, w p) ≤ 12000017
  second : ∀ A ⊆ S, ∀ B ⊆ S, A.card ≤ 13 → B.card ≤ 21 →
    (∑ p ∈ S, w p) + (∑ p ∈ A, w p) + (∑ p ∈ B, w p) ≤ 13000017
  third : ∀ A ⊆ S, ∀ B ⊆ S, A.card ≤ 2 → B.card ≤ 9 →
    2*(∑ p ∈ S, w p) + (∑ p ∈ A, w p) + (∑ p ∈ B, w p) ≤ 13000017

def raiseBy (b : ℕ) (A B : Finset GridPt) (p : GridPt) :=
  b + (if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0)

private theorem weight_raise {S A B : Finset GridPt} (ha : A ⊆ S) (hb : B ⊆ S)
    (w : GridPt → ℕ) (b : ℕ) :
    (∑ p ∈ S, raiseBy b A B p * w p) =
      b*(∑ p ∈ S, w p) + (∑ p ∈ A, w p) + ∑ p ∈ B, w p := by
  simp only [raiseBy,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,inter_eq_right.mpr hb]

private theorem cost_raise {S A B : Finset GridPt} (ha : A ⊆ S) (hb : B ⊆ S)
    (hc : S.card = 23) (b : ℕ) (h : b = 1 ∨ b = 2) :
    (∑ p ∈ S, raiseBy b A B p * (raiseBy b A B p + 1) / 2) ≤
      23*(b*(b+1)/2) + A.card*(b+2) + B.card*(b+1) := by
  have he (p) : raiseBy b A B p * (raiseBy b A B p + 1) / 2 ≤
      b*(b+1)/2 + (if p ∈ A then b+2 else 0) + (if p ∈ B then b+1 else 0) := by
    unfold raiseBy
    rcases h with rfl|rfl <;> split_ifs <;> decide
  have hv := sum_le_sum (s:=S) fun p _ => he p
  simpa only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,
    inter_eq_right.mpr hb,sum_const,smul_eq_mul,hc,Nat.mul_add] using hv

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

private theorem equation_bound (hne : ¬Root13 n j) {k : ℕ} (hk : k ≤ 13)
    (m : GridPt → ℕ) (hm : ∀ p, m p ≤ 4) (hc : strongCount n j = 23)
    (hex : ∃ F : Biv, F ≠ 0 ∧ F.totalDegree ≤ k ∧ (∀ d, (F.coeff d).natAbs ≤ 2^2700) ∧
      ∀ p ∈ points n j, ∀ e : Exp2, e 0 + e 1 < m p → (shiftAt (center p) F).coeff e = 0) :
    (∑ p ∈ points n j, m p * score n j p) ≤ 1000000*k+17 := by
  by_contra! h
  obtain ⟨F,hf,df,bf,hz⟩ := hex
  have hw : n^(1000000*k+17) <
      (∏ p ∈ points n j, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000 := by
    refine (Nat.pow_lt_pow_right (by omega : 1 < n) h).trans_le ?_
    rw [← prod_pow_eq_pow_sum,← prod_pow]
    refine prod_le_prod fun p hp => ?_
    have hpos : 0 < Nat.gcd (n-p.1) (j-p.2) :=
      Nat.gcd_pos_of_pos_left _ (by have := (mem_points.mp hp).1; omega)
    rw [← pow_mul, Nat.mul_comm (m p) 1000000, pow_mul _ 1000000, Nat.mul_comm (m p), pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self n (pow_pos hpos _).ne') _
  have ht : (∑ p ∈ points n j, m p) ≤ 135 := by
    refine (sum_le_sum (g:=fun _ => 4) (fun p _ => hm p)).trans ?_
    rw [sum_const,smul_eq_mul,points_card,hc]
    decide
  exact hne ⟨F,hf,df.trans hk,bf,weighted15_root (PeakBoundary.triple_large hij hj hbad hr)
    (by omega : 8 ≤ j) (by omega : j ≤ n) (hk.trans (by decide)) (point_bounds hij hj hbad)
    ht hw df (fun d => (bf d).trans (Nat.pow_le_pow_right (by decide) (by decide))) hz⟩

theorem caps (hc : strongCount n j = 23) (hne : ¬Root13 n j) :
    Caps (points n j) (score n j) := by
  have hs := (points_card n j).trans hc
  have hg := point_bounds hij hj hbad
  have hm (b) (hb : b ≤ 2) (A B : Finset GridPt) (p) : raiseBy b A B p ≤ 4 := by
    unfold raiseBy
    split_ifs <;> omega
  constructor
  · intro A ha hA
    have hc' := cost_raise (empty_subset _) ha hs 2 (Or.inr rfl)
    have hu := equation_bound hij hj hbad hr hne (by decide : 12 ≤ 13) _
      (hm 2 le_rfl ∅ A) hc (Centered.exists_twelve hg (hc'.trans (by rw [card_empty];omega)))
    rwa [weight_raise (empty_subset _) ha,sum_empty,add_zero] at hu
  · intro A ha B hb hA hB
    have hc' := cost_raise ha hb hs 1 (Or.inl rfl)
    have hu := equation_bound hij hj hbad hr hne (le_refl 13) _
      (hm 1 (by decide) A B) hc (Centered.exists_thirteen hg (hc'.trans (by omega)))
    rwa [weight_raise ha hb,one_mul] at hu
  · intro A ha B hb hA hB
    have hc' := cost_raise ha hb hs 2 (Or.inr rfl)
    have hu := equation_bound hij hj hbad hr hne (le_refl 13) _
      (hm 2 le_rfl A B) hc (Centered.exists_thirteen hg (hc'.trans (by omega)))
    rwa [weight_raise ha hb] at hu

end Erdos699.Peaks.Eight.Quint.TwentyThree
