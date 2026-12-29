module

public import Erdos699.EightSoloSingular

/-!
# Two labels require two singularities or a triple point

A point with zero linear and quadratic terms has multiplicity at least
three. If there is only one singular point on a free row having at most
two large marks, the other marks contribute at most n^0.307708 in total.
The remaining mass exceeds n^0.692289, too much for a double point.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 JointForm.SoloGrid.Contact

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

variable {n j t s : ℕ}

def TriplePoint (P : Poly) (t s : ℕ) : Prop :=
  Singular P t s ∧ (translate P t s).c = 0 ∧ (translate P t s).x = 0 ∧
    (translate P t s).u = 0

theorem triple_at (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t < 8) (hs : s ∈ largeMarks n j t)
    (hg : n^571458 ≤ (Nat.gcd (n-t) (j-s))^1000000) : TriplePoint P t s := by
  have hsing := singular_at P hij hj hbad hr hc ht hs
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 307708 ≤ 571458)).trans hg)
  have hle := mark_le hij hj hbad ht (mem_filter.mp hs).1
  have h := double_power P hij hj hbad hr hc.2.1 hc.2.2.1 ht hle
    hsing.1 hsing.2.1 hsing.2.2
  refine ⟨hsing,?_,?_,?_⟩
  · by_contra he
    exact hg.not_gt (h (Or.inl he))
  · by_contra he
    exact hg.not_gt (h (Or.inr (Or.inl he)))
  by_contra he
  exact hg.not_gt (h (Or.inr (Or.inr he)))

theorem unique_singular_heavy (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hle : (largeMarks n j t).card ≤ 2)
    (hs : s ∈ largeMarks n j t)
    (hu : ∀ u ∈ largeMarks n j t, s ≠ u → ¬ Singular P t u) :
    n^692289 < (Nat.gcd (n-t) (j-s))^1000000 := by
  have ht' : t < 8 := by simp at ht; omega
  have hpos : 0 < n := by omega
  have hcap : ((largeMarks n j t).erase s).card ≤ 1 := by
    rw [card_erase_of_mem hs]
    omega
  have hsmall (u : ℕ) (hmem : u ∈ (largeMarks n j t).erase s) :
      (Nat.gcd (n-t) (j-u))^1000000 ≤ n^307708 := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hmem
    exact (lt_of_not_ge (fun hg => hu u hm hne.symm
      (singular_at P hij hj hbad hr hc ht' hm hg))).le
  have hrest := prod_le_prod hsmall
  rw [prod_const,← pow_mul] at hrest
  have hle' : 307708*((largeMarks n j t).erase s).card ≤ 307708 := by omega
  have hq := heavy_product hij hj hbad hr ht
  rw [← prod_pow,← mul_prod_erase _ _ hs] at hq
  by_contra! h
  apply hq.not_ge
  apply (Nat.mul_le_mul h (hrest.trans (Nat.pow_le_pow_right hpos hle'))).trans_eq
  rw [← pow_add]

theorem two_label_singular (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hle : (largeMarks n j t).card ≤ 2) :
    (∃ s ∈ largeMarks n j t, ∃ u ∈ largeMarks n j t, s ≠ u ∧ Singular P t s ∧ Singular P t u) ∨
    ∃ s ∈ largeMarks n j t, TriplePoint P t s := by
  have ht' : t < 8 := by simp at ht; omega
  have hn : 0 < n := by omega
  by_cases h1 : (largeMarks n j t).card ≤ 1
  · obtain ⟨s,hm,_,hg,hq⟩ := heavy_point_one hij hj hbad hr ht h1
    have hs : s ∈ largeMarks n j t := mem_filter.mpr ⟨hm,hg⟩
    exact Or.inr ⟨s,hs,triple_at P hij hj hbad hr hc ht' hs
      ((Nat.pow_le_pow_right hn (by decide : 571458 ≤ 999997)).trans hq)⟩
  obtain ⟨s,hs,hsg,_⟩ := singular_row P hij hj hbad hr hc ht (by omega)
  by_cases hu : ∃ u ∈ largeMarks n j t, s ≠ u ∧ Singular P t u
  · obtain ⟨u,hm,hne,hu⟩ := hu
    exact Or.inl ⟨s,hs,u,hm,hne,hsg,hu⟩
  push Not at hu
  have hq := unique_singular_heavy P hij hj hbad hr hc ht hle hs hu
  exact Or.inr ⟨s,hs,triple_at P hij hj hbad hr hc ht' hs
    ((Nat.pow_le_pow_right hn (by decide : 571458 ≤ 692289)).trans hq.le)⟩

end Erdos699.Peaks.Eight.Solo
