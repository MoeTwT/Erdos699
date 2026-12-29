module

public import Erdos699.EightSoloNoQuartic
public import Erdos699.EightSoloGridEscapeTall
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Quartic interpolation on two subsets of the strong support

The input polynomial has no height restriction. On the small grid one
can replace it by a short polynomial preserving all required zeros.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 LineCover

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j : ℕ}

theorem off_line_interpolation (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {l : Line} (hl : valid l)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) :
    ∃ t : ℕ, t < 8 ∧ ∃ s ∈ strongMarks n j t, ¬hit t s l ∧ P.val t s ≠ 0 := by
  by_contra! h
  let A := fun t => (strongMarks n j t).filter fun s => ¬hit t s l
  let B := (range 8).sigma A
  let S := B.image fun p => (p.1,p.2)
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 ∧ P.val p.1 p.2 = 0 := by
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht8 := mem_range.mp ht
    obtain ⟨hm,ho⟩ := mem_filter.mp hs
    exact ⟨ht8,(mark_le hij hj hbad ht8 (mem_filter.mp hm).1).trans_lt ht8,h t ht8 s hm ho⟩
  obtain ⟨Q,hQ,hz,hb,hgrid⟩ := shrink_all S (fun p hp => ⟨(mem p hp).1,(mem p hp).2.1⟩)
    P hne (fun p hp => (mem p hp).2.2)
  apply small_not_zero hij hj hbad hr (no_small_curve hij hj hbad hr) Q hQ hgrid
  apply force_off_strong Q hij hj hbad hl (hb n j (by omega) (by omega))
  intro t ht s hs ho
  apply hz (t,s)
  exact mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr
    ⟨mem_range.mpr ht,mem_filter.mpr ⟨hs,ho⟩⟩,rfl⟩

theorem free_interpolation (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (h0 : P.val 0 0 = 0) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), ∃ s ∈ strongMarks n j t, P.val t s ≠ 0 := by
  by_contra! h
  let T : Finset ℕ := {3,4,6,7}
  let B := T.sigma (strongMarks n j)
  let S := insert ((0,0) : ℕ × ℕ) (B.image fun p => (p.1,p.2))
  have ht8 (t : ℕ) (ht : t ∈ T) : t < 8 := by simp [T] at ht; omega
  have mem (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 ∧ P.val p.1 p.2 = 0 := by
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨by decide,by decide,h0⟩
    obtain ⟨⟨t,s⟩,hB,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hB
    have ht' := ht8 t ht
    exact ⟨ht',(mark_le hij hj hbad ht' (mem_filter.mp hs).1).trans_lt ht',h t ht s hs⟩
  obtain ⟨Q,hQ,hz,hb,hgrid⟩ := shrink_all S (fun p hp => ⟨(mem p hp).1,(mem p hp).2.1⟩)
    P hne (fun p hp => (mem p hp).2.2)
  have hval (t s : ℕ) (ht : t < 8) (hs : s ≤ t) (hm : (t,s) ∈ S) :
      Nat.gcd (n-t) (j-s) ∣ (Q.val n j).natAbs := by
    have hd := Q.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
    have hzero : Q.val t s = 0 := hz (t,s) hm
    rw [hzero,sub_zero] at hd
    exact Int.natAbs_dvd_natAbs.mpr hd
  apply small_not_zero hij hj hbad hr (no_small_curve hij hj hbad hr) Q hQ hgrid
  apply Int.natAbs_eq_zero.mp
  apply strong_quartic_zero hij hj hbad hr (hb n j (by omega) (by omega))
  · exact hval 0 0 (by decide) le_rfl (mem_insert_self ..)
  intro t ht
  apply strong_row_pay hij hj hbad hr ht
  intro s hs
  exact hval t s (ht8 t ht) (mark_le hij hj hbad (ht8 t ht) (mem_filter.mp hs).1)
    (mem_insert_of_mem (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨ht,hs⟩,rfl⟩))

end Erdos699.Peaks.Eight.Solo
