module

public import Erdos699.EightThirteenCaps
public import Erdos699.EightSoloNoQuartic
public import Erdos699.EightMoreSingle
import all Erdos699.EightSoloPrimeStrongHeavy
import all Erdos699.EightSoloLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Integer weights on each free section -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyThree
open Finset Solo ShortSpan Conic025 Quartic025

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1600000

abbrev frees : Finset ℕ := {3,4,6,7}
abbrev occupied : Finset ℕ := {0,1,2,5}
def freeSet (n j : ℕ) := frees.biUnion (rowPoints n j)

variable {n j t : ℕ}

theorem row_disjoint {s : ℕ} (h : s ≠ t) :
    Disjoint (rowPoints n j s) (rowPoints n j t) :=
  disjoint_left.mpr fun _ hp hq => h ((mem_rowPoints.mp hp).1.symm.trans (mem_rowPoints.mp hq).1)

theorem free_rows_disjoint (n j : ℕ) : (frees : Set ℕ).PairwiseDisjoint (rowPoints n j) :=
  fun _ _ _ _ h => row_disjoint h

theorem free_rows_split (n j : ℕ) : Disjoint (freeSet n j) (occupiedPoints n j) := by
  apply disjoint_left.mpr
  intro p hf ho
  obtain ⟨t,ht,hs⟩ := mem_biUnion.mp hf
  have he := (mem_rowPoints.mp hs).1
  have hm := (mem_occupiedPoints.mp ho).1
  rw [he] at hm
  simp only [frees,mem_insert,mem_singleton] at ht hm
  omega

theorem free_rows_union (n j : ℕ) : freeSet n j ∪ occupiedPoints n j = points n j := by
  ext p
  rw [mem_union,freeSet,mem_biUnion,mem_occupiedPoints,mem_points]
  simp only [mem_rowPoints,frees,mem_insert,mem_singleton]
  constructor
  · rintro (⟨t,ht,he,hp⟩|⟨ht,hp⟩)
    · exact ⟨by omega,by rw [he];exact hp⟩
    exact ⟨by omega,hp⟩
  rintro ⟨ht,hp⟩
  by_cases h : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 5
  · exact Or.inr ⟨h,hp⟩
  exact Or.inl ⟨p.1,by omega,rfl,hp⟩

theorem part {t : ℕ} (ht : t ∈ frees) : rowPoints n j t ⊆ freeSet n j :=
  fun _ hp => mem_biUnion.mpr ⟨t,ht,hp⟩

theorem mass_log {S : Finset GridPt} {e : ℕ} (hn : 1 < n)
    (hw : n^e < (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2))^1000000) :
    e < (∑ p ∈ S, score n j p) + S.card := by
  have hs : (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2))^1000000 ≤
      n^((∑ p ∈ S, score n j p)+S.card) := by
    rw [← prod_pow,← show ∑ _p ∈ S, 1 = S.card by simp,← sum_add_distrib,← prod_pow_eq_pow_sum]
    exact prod_le_prod fun _ _ => (Nat.lt_pow_succ_log_self hn _).le
  exact (Nat.pow_lt_pow_iff_right hn).mp (hw.trans_le hs)

private theorem row_scale {a X : ℕ} (ha : 0 < a) (hn : a^500000000 ≤ n)
    (hX : X ≤ a^72 * n) : X^1000000 ≤ n^1000001 := by
  have h2 : (a^72)^1000000 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right ha (by decide : 72*1000000 ≤ 500000000)).trans hn
  refine (Nat.pow_le_pow_left hX _).trans ?_
  rw [mul_pow,show 1000001 = 1000000+1 by decide,pow_succ' n 1000000]
  exact Nat.mul_le_mul_right _ h2

variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem row_high (ht : t < 8) : ∑ p ∈ rowPoints n j t, score n j p ≤ 1000001 := by
  let U := rowPoints n j t
  have hc : U.card ≤ 8 := (rowPoints_le hij hj hbad ht).trans ht
  have hd := weighted_grid_overlap (n:=n) (j:=j) (m:=fun _ => 1) (X:=n-t)
    (by omega) (by omega) (S:=U) (fun p hp => point_bounds hij hj hbad p (rowPoints_subset ht hp))
    (by intro p hp; rw [pow_one,(mem_rowPoints.mp hp).1]; exact Nat.gcd_dvd_left _ _)
  simp only [pow_one,sum_const,smul_eq_mul,mul_one] at hd
  have h1 : (∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2)) ≤ 2^72 * n :=
    (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (by omega)) hd).trans
      (Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) hc).trans (by decide)) (Nat.sub_le _ _))
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp
  refine le_trans (b:=(∏ p ∈ U, Nat.gcd (n-p.1) (j-p.2))^1000000) ?_ ?_
  · rw [← prod_pow,← prod_pow_eq_pow_sum]
    refine prod_le_prod fun p hp => Nat.pow_log_le_self n ?_
    have := (mem_rowPoints.mp hp).1
    exact (pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)) _).ne'
  exact row_scale (by decide) (PeakBoundary.triple_large hij hj hbad hr) h1

theorem row_low (ht : t ∈ frees) :
    999990 ≤ (∑ p ∈ rowPoints n j t, score n j p) + 2000*((t+1)-(rowPoints n j t).card) := by
  change t ∈ ({3,4,6,7} : Finset ℕ) at ht
  have ht' : t < 8 := by simp at ht; omega
  let g := fun s => Nat.gcd (n-t) (j-s)
  let S := strongMarks n j t
  let W := (marks n j t).filter fun s => ¬n^1997 < (g s)^1000000
  have hc : S.card + W.card ≤ t+1 := by
    have hs : marks n j t ⊆ range (t+1) := fun _ hm =>
      mem_range.mpr (Nat.lt_succ_of_le (mark_le hij hj hbad ht' hm))
    apply le_trans _ ((card_le_card hs).trans (card_range (t+1)).le)
    exact (card_filter_add_card_filter_not (s:=marks n j t)
      (fun s => n^1997 < (g s)^1000000)).le
  let P := ∏ s ∈ marks n j t, g s
  have hp : 0 < P := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : n-t ∣ 420*P := by
    apply row_pay hij hj hbad ht' (free hr ht)
    intro p hp s _ he
    exact dvd_prod_of_mem g (show s ∈ marks n j t from mem_image.mpr ⟨p,hp,he⟩)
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
  have hw : (∏ s ∈ W, g s)^1000000 ≤ n^(1997*W.card) := by
    rw [← prod_pow,pow_mul,← prod_const]
    apply prod_le_prod
    intro s hs
    exact le_of_not_gt (mem_filter.mp hs).2
  have he : P = (∏ s ∈ S, g s) * (∏ s ∈ W, g s) :=
    (prod_filter_mul_prod_filter_not (marks n j t) (fun s => n^1997 < (g s)^1000000) g).symm
  rw [he,mul_pow] at hP
  have hl : n^(999999-1997*W.card) < (∏ p ∈ rowPoints n j t,
      Nat.gcd (n-p.1) (j-p.2))^1000000 := by
    rw [rowPoints,prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    apply Nat.lt_of_mul_lt_mul_right (a:=n^(1997*W.card))
    rw [← pow_add,Nat.sub_add_cancel (by omega : 1997*W.card ≤ 999999)]
    exact hP.trans_le (Nat.mul_le_mul_left _ hw)
  have hh := mass_log (by omega : 1 < n) hl
  rw [rowPoints_card] at hh ⊢
  change (strongMarks n j t).card + W.card ≤ t+1 at hc
  clear * - hh ht' hc
  generalize hgen : (∑ p ∈ rowPoints n j t, score n j p) = u at hh ⊢
  omega

theorem free_low :
    4000000 ≤ (∑ p ∈ freeSet n j, score n j p) + 2000*(24-(freeSet n j).card)+40 := by
  have h := sum_le_sum (s:=frees) (fun _ ht => row_low hij hj hbad hr ht)
  have hk : ∀ t ∈ frees, (rowPoints n j t).card ≤ t+1 :=
    fun t ht => rowPoints_le hij hj hbad (by simp [frees] at ht;omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_tsub_distrib _ hk,
    ← card_biUnion (free_rows_disjoint n j),← sum_biUnion (free_rows_disjoint n j),
    show frees.card = 4 by decide,show ∑ t ∈ frees, (t+1) = 24 by decide +kernel] at h
  unfold freeSet
  omega

end Erdos699.Peaks.Eight.Quint.TwentyThree
