module

public import Erdos699.EightSoloCurveLine
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The quartic at the eighteen-mark boundary

At most fourteen large points remain after removing a row containing
four of the eighteen large marks. Interpolate there and recover every
point with sufficiently large gcd. The resulting quartic has nonzero
Y⁴ coefficient, since it now contains the removed row's four marks.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1200000

theorem eighteen_curve {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) (he : largeCount n j ≤ 18) :
    ∃ P : Poly, P.k ≠ 0 ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) ∧
      P.val n j = 0 ∧
      (∀ t : ℕ, t < 8 → ∀ s ∈ largeMarks n j t, P.val t s = 0) ∧
      ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → 2^145 < Nat.gcd (n-t) (j-s) → P.val t s = 0 := by
  obtain ⟨w,hw,h4⟩ := hex
  let B := ((range 8).erase w).sigma (largeMarks n j)
  let S := B.image fun p => (p.1,p.2)
  have count : S.card ≤ 14 := by
    apply card_image_le.trans
    unfold B
    rw [card_sigma]
    rw [largeCount,← add_sum_erase _ _ (mem_range.mpr hw)] at he
    omega
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht8 := mem_range.mp (mem_of_mem_erase ht)
    have hm : s ∈ marks n j t := (mem_filter.mp hs).1
    exact ⟨ht8,(mark_le hij hj hbad ht8 hm).trans_lt ht8⟩
  obtain ⟨P,hne,hz,hb,hgrid⟩ := Box.fourteen_points count mem
  have hp : P.val n j = 0 := by
    apply P.force_away_large hij hj hbad hw (hb n j (by omega) (by omega))
    intro t ht htw s hs hg
    apply hz (t,s)
    exact mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr
      ⟨mem_erase.mpr ⟨htw,mem_range.mpr ht⟩,mem_filter.mpr ⟨hs,hg⟩⟩,rfl⟩
  have hg := P.large_grid hij hj hgrid hp
  refine ⟨P,?_,hgrid,hp,?_,hg⟩
  · intro hk
    exact (Nat.not_succ_le_self 3) (h4.trans (P.three_large hij hj hbad hr hw hne hk hgrid hp))
  intro t ht s hs
  obtain ⟨hm,hs'⟩ := mem_filter.mp hs
  exact hg t ht s (mark_le hij hj hbad ht hm) hs'

end Erdos699.Peaks.Eight.Quartic025
