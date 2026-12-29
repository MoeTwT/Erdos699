module

public import Erdos699.EightSoloGridSmooth
public import Erdos699.EightSoloPrimeHeavy
public import Erdos699.EightSoloCurveEquality

/-!
# A singularity forced by a sparse free row

On a free row at most three large marks force a gcd of exponent at
least 333332 millionths. The order-thirteen estimate at a smooth point
only allows exponents below 307708 millionths. Hence both linear
coefficients of the translated quartic vanish at such a mark.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 JointForm.SoloGrid.Contact

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

variable {n j t s : ℕ}

def Singular (P : Poly) (t s : ℕ) : Prop :=
  P.val t s = 0 ∧ (translate P t s).d = 0 ∧ (translate P t s).y = 0

def SmallCurve (P : Poly) (n j : ℕ) : Prop :=
  P.k ≠ 0 ∧ (∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 → (P.val x y).natAbs ≤ 2^145) ∧
    P.val n j = 0 ∧ ∀ x : ℕ, x < 8 → ∀ y ∈ largeMarks n j x, P.val x y = 0

theorem singular_at (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t < 8) (hs : s ∈ largeMarks n j t)
    (hg : n^307708 ≤ (Nat.gcd (n-t) (j-s))^1000000) : Singular P t s := by
  obtain ⟨_,hl,hp,hgrid⟩ := hc
  have h0 := hgrid t ht s hs
  have hle := mark_le hij hj hbad ht (mem_filter.mp hs).1
  have h := smooth_power P hij hj hbad hr hl hp ht hle h0
  refine ⟨h0,?_,?_⟩
  · by_contra hd
    exact hg.not_gt (h (Or.inl hd))
  by_contra hy
  exact hg.not_gt (h (Or.inr hy))

theorem singular_row (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hle : (largeMarks n j t).card ≤ 3) :
    ∃ s ∈ largeMarks n j t, Singular P t s ∧
      n^333332 ≤ (Nat.gcd (n-t) (j-s))^1000000 := by
  obtain ⟨s,hm,_,hbig,hg⟩ := heavy_point_three hij hj hbad hr ht hle
  have hs : s ∈ largeMarks n j t := mem_filter.mpr ⟨hm,hbig⟩
  exact ⟨s,hs,singular_at P hij hj hbad hr hc (by simp at ht; omega) hs
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 307708 ≤ 333332)).trans hg),hg⟩

theorem free_capacity (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    (largeMarks n j 3).card + (largeMarks n j 4).card +
      (largeMarks n j 6).card + (largeMarks n j 7).card + 4 ≤ largeCount n j := by
  have one (t : ℕ) (ht : t < 8) : 1 ≤ (largeMarks n j t).card := by
    obtain ⟨s,hm,_,hg⟩ := visible_mark145 hij hj hbad hr ht
    exact card_pos.mpr ⟨s,mem_filter.mpr ⟨hm,hg⟩⟩
  have := one 0 (by decide)
  have := one 1 (by decide)
  have := one 2 (by decide)
  have := one 5 (by decide)
  simp only [largeCount,sum_range_succ,sum_range_zero]
  omega

theorem singular_or_twenty (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j) :
    (∃ t ∈ ({3,4,6,7} : Finset ℕ), ∃ s ∈ largeMarks n j t, Singular P t s ∧
      n^333332 ≤ (Nat.gcd (n-t) (j-s))^1000000) ∨ 20 ≤ largeCount n j := by
  by_cases h : ∃ t ∈ ({3,4,6,7} : Finset ℕ), (largeMarks n j t).card ≤ 3
  · obtain ⟨t,ht,hc'⟩ := h
    exact Or.inl ⟨t,ht,singular_row P hij hj hbad hr hc ht hc'⟩
  push Not at h
  have := h 3 (by decide)
  have := h 4 (by decide)
  have := h 6 (by decide)
  have := h 7 (by decide)
  have := free_capacity hij hj hbad hr
  right
  omega

theorem eighteen_singular (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : largeCount n j ≤ 18) :
    ∃ P : Poly, SmallCurve P n j ∧ ∃ t ∈ ({3,4,6,7} : Finset ℕ),
      ∃ s ∈ largeMarks n j t, Singular P t s ∧
        n^333332 ≤ (Nat.gcd (n-t) (j-s))^1000000 := by
  obtain ⟨P,hk,hl,hp,hg,_⟩ := eighteen_curve hij hj hbad hr (four_large hij hj hbad hr) he
  have hc : SmallCurve P n j := ⟨hk,hl,hp,hg⟩
  exact ⟨P,hc,(singular_or_twenty P hij hj hbad hr hc).resolve_right (by omega)⟩

end Erdos699.Peaks.Eight.Solo
