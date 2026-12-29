module

public import Erdos699.EightSoloStrong
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Fourteen strong marks on free rows in the absence of a small quartic

A short quartic passes through the origin and at most thirteen strong marks.
The free row products force its value at the candidate
to vanish. Four large marks on a row ensure the leading coefficient
in the second variable is nonzero.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Conic025 Quartic025

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

theorem small_not_zero (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hl : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) :
    P.val n j ≠ 0 := by
  intro hp
  apply hnc P
  refine ⟨?_,hl,hp,?_⟩
  · intro hk
    obtain ⟨u,hu,h4⟩ := four_large hij hj hbad hr
    exact (Nat.not_succ_le_self 3) (h4.trans (P.three_large hij hj hbad hr hu hne hk hl hp))
  intro t ht s hs
  obtain ⟨hmark,hs'⟩ := mem_filter.mp hs
  exact P.large_grid hij hj hl hp t ht s (mark_le hij hj hbad ht hmark) hs'

theorem fourteen_free_of_no_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hnc : ∀ P : Poly, ¬SmallCurve P n j) :
    14 ≤ ∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card := by
  by_contra! h
  let T : Finset ℕ := {3,4,6,7}
  let B := T.sigma (strongMarks n j)
  let S := insert ((0,0) : ℕ × ℕ) (B.image fun p => (p.1,p.2))
  have ht8 (t : ℕ) (ht : t ∈ T) : t < 8 := by simp [T] at ht; omega
  have hc : S.card ≤ 14 := by
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply card_image_le.trans
    rw [show B = T.sigma (strongMarks n j) by rfl,card_sigma]
    exact Nat.le_of_lt_succ h
  have hm (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨by decide,by decide⟩
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht' := ht8 t ht
    exact ⟨ht',(mark_le hij hj hbad ht' (mem_filter.mp hs).1).trans_lt ht'⟩
  obtain ⟨P,hne,hz,hb,hl⟩ := Box.fourteen_points hc hm
  have hval (t s : ℕ) (ht : t < 8) (hs : s ≤ t) (hm : (t,s) ∈ S) :
      Nat.gcd (n-t) (j-s) ∣ (P.val n j).natAbs := by
    have hd := P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
    have hzero : P.val t s = 0 := hz (t,s) hm
    rw [hzero,sub_zero] at hd
    exact Int.natAbs_dvd_natAbs.mpr hd
  have hzero : P.val n j = 0 := by
    apply Int.natAbs_eq_zero.mp
    apply strong_quartic_zero hij hj hbad hr (hb n j (by omega) (by omega))
    · exact hval 0 0 (by decide) le_rfl (mem_insert_self ..)
    intro t ht
    apply strong_row_pay hij hj hbad hr ht
    intro s hs
    exact hval t s (ht8 t ht) (mark_le hij hj hbad (ht8 t ht) (mem_filter.mp hs).1)
      (mem_insert_of_mem (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨ht,hs⟩,rfl⟩))
  exact small_not_zero hij hj hbad hr hnc P hne hl hzero

end Erdos699.Peaks.Eight.Solo
