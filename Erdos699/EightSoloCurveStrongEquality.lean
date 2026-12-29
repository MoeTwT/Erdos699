module

public import Erdos699.EightSoloCurveStrong
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Recovering all large marks from just eighteen strong ones

After interpolating the fourteen strong marks off the chosen row, the
determinant cost is at most n and the remaining grid divisors cost
71892 millionths. The new quartic therefore vanishes at the candidate
and on every grid point whose gcd exceeds the fixed local height.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Slots ShortSpan PairMass LineCover Quartic025

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

theorem force_away_strong (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {w : ℕ} (hw : w < 8) (hb : (P.val n j).natAbs ≤ 2^145*n^4)
    (hz : ∀ t : ℕ, t < 8 → t ≠ w → ∀ s ∈ strongMarks n j t, P.val t s = 0) :
    P.val n j = 0 := by
  have hdiv : (∏ p ∈ primes n, top n 8 p) ∣ strongLoss n j*((P.val n j).natAbs*(n-w)) := by
    apply LineCover.charge (Subset.refl _)
    intro p hm
    obtain ⟨ht,hs,hn,hy,_⟩ := point hij hj hbad hm
    by_cases he : n%p = w
    · rw [he] at hn
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hn _) _
    have hg := Nat.dvd_gcd hn hy
    by_cases hl : (Nat.gcd (n-n%p) (j-j%p))^1000000 ≤ n^1997
    · exact dvd_mul_of_dvd_left (hg.trans (weak_dvd ht (by omega) hl)) _
    have hmk : j%p ∈ marks n j (n%p) := by
      obtain ⟨hpr,h8,_⟩ := PairMass.mem hm
      exact mem_image.mpr ⟨p,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,Nat.dvd_sub_mod n,by omega⟩,h8⟩,rfl⟩
    have hd := P.grid_dvd (by omega : n%p ≤ n) (by omega : j%p ≤ j)
    rw [hz _ ht he _ (mem_filter.mpr ⟨hmk,lt_of_not_ge hl⟩),sub_zero] at hd
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (hg.trans (Int.natAbs_dvd_natAbs.mpr hd)) _) _
  have hbudget : (strongLoss n j*2^145)^1000000 ≤ n^71910 := by
    have hc := GridSupport.scale_bound (by decide : 0 < 2) (le_refl ((2:ℕ)^145))
      (large hij hj hbad) (by decide : 145*1000000 ≤ 100000000*2)
    rw [mul_pow]
    refine (Nat.mul_le_mul (strongLoss_le (by omega)) hc).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  by_contra hne
  have hpos : 0 < strongLoss n j*((P.val n j).natAbs*(n-w)) :=
    Nat.mul_pos (strongLoss_pos (by omega)) (Nat.mul_pos (Int.natAbs_pos.mpr hne) (by omega))
  apply (high_with hij hj hbad hbudget).not_ge
  apply (Nat.le_of_dvd hpos hdiv).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul hb (Nat.sub_le n w)).trans
  rw [Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide)) _)

theorem strong_eighteen_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t ∈ ({3,4,6,7} : Finset ℕ), 4 ≤ (strongMarks n j t).card)
    (he : strongCount n j ≤ 18) :
    ∃ P : Poly, P.k ≠ 0 ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) ∧
      P.val n j = 0 ∧
      (∀ t : ℕ, t < 8 → ∀ s ∈ largeMarks n j t, P.val t s = 0) ∧
      ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → 2^145 < Nat.gcd (n-t) (j-s) → P.val t s = 0 := by
  obtain ⟨w,hm,h4⟩ := hex
  have hw : w < 8 := by simp at hm; omega
  let B := ((range 8).erase w).sigma (strongMarks n j)
  let S := B.image fun p => (p.1,p.2)
  have count : S.card ≤ 14 := by
    apply card_image_le.trans
    unfold B
    rw [card_sigma]
    rw [strongCount,← add_sum_erase _ _ (mem_range.mpr hw)] at he
    omega
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht8 := mem_range.mp (mem_of_mem_erase ht)
    have hmk : s ∈ marks n j t := (mem_filter.mp hs).1
    exact ⟨ht8,(mark_le hij hj hbad ht8 hmk).trans_lt ht8⟩
  obtain ⟨P,hne,hz,hb,hgrid⟩ := Box.fourteen_points count mem
  have hp : P.val n j = 0 := by
    apply force_away_strong P hij hj hbad hw (hb n j (by omega) (by omega))
    intro t ht htw s hs
    apply hz (t,s)
    exact mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨mem_erase.mpr ⟨htw,mem_range.mpr ht⟩,hs⟩,rfl⟩
  have hg := P.large_grid hij hj hgrid hp
  refine ⟨P,?_,hgrid,hp,?_,hg⟩
  · intro hk
    obtain ⟨u,hu,h4'⟩ := four_large hij hj hbad hr
    exact (Nat.not_succ_le_self 3) (h4'.trans (P.three_large hij hj hbad hr hu hne hk hgrid hp))
  intro t ht s hs
  obtain ⟨hmark,hs'⟩ := mem_filter.mp hs
  exact hg t ht s (mark_le hij hj hbad ht hmark) hs'

end Erdos699.Peaks.Eight.Solo
