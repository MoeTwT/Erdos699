module

public import Erdos699.EightSoloSingular
public import Erdos699.EightSoloCurveSecant
public import Erdos699.Eight025FreeShape

/-!
# A pair of singularities on the quartic through thirteen free marks

Two different free rows have at most three labels each. Each supplies
a singularity by the contact bound. The line through these two points
contains no further root with natural coordinates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025 JointForm.SoloGrid.Contact LineCover

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j t u s v : ℕ}

def IsolatedPair (P : Poly) (n j : ℕ) : Prop :=
  ∃ t ∈ ({3,4,6,7} : Finset ℕ), ∃ s ∈ largeMarks n j t,
  ∃ u ∈ ({3,4,6,7} : Finset ℕ), ∃ v ∈ largeMarks n j u,
    valid ((t,s),(u,v)) ∧ Singular P t s ∧ Singular P u v ∧
    ∀ r z : ℕ, P.val r z = 0 → hit r z ((t,s),(u,v)) →
      (r,z) = (t,s) ∨ (r,z) = (u,v)

theorem isolate (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hs : s ∈ largeMarks n j t)
    (hu : u ∈ ({3,4,6,7} : Finset ℕ)) (hv : v ∈ largeMarks n j u)
    (hne : (t,s) ≠ (u,v)) (h1 : Singular P t s) (h2 : Singular P u v) :
    IsolatedPair P n j := by
  have ht8 : t < 8 := by simp at ht; omega
  have hu8 : u < 8 := by simp at hu; omega
  have hline : valid ((t,s),(u,v)) :=
    ⟨ht8,mark_le hij hj hbad ht8 (mem_filter.mp hs).1,
      hu8,mark_le hij hj hbad hu8 (mem_filter.mp hv).1,hne⟩
  refine ⟨t,ht,s,hs,u,hu,v,hv,hline,h1,h2,?_⟩
  intro r z hroot hhit
  by_contra! he
  exact no_third_root P hij hj hbad hr hc.1 hc.2.1 hc.2.2.1 hline
    h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 hroot he.1 he.2 hhit

theorem two_sparse {a : ℕ} {f : ℕ → ℕ}
    (hl : ∀ t ∈ ({3,4,6,7} : Finset ℕ), a ≤ f t)
    (he : f 3 + f 4 + f 6 + f 7 ≤ a+11) :
    ∃ t ∈ ({3,4,6,7} : Finset ℕ), ∃ u ∈ ({3,4,6,7} : Finset ℕ),
      t ≠ u ∧ f t ≤ 3 ∧ f u ≤ 3 := by
  by_contra! h
  have := hl 3 (by decide)
  have := hl 4 (by decide)
  have := hl 6 (by decide)
  have := hl 7 (by decide)
  have := h 3 (by decide) 4 (by decide) (by decide)
  have := h 3 (by decide) 6 (by decide) (by decide)
  have := h 3 (by decide) 7 (by decide) (by decide)
  have := h 4 (by decide) 6 (by decide) (by decide)
  have := h 4 (by decide) 7 (by decide) (by decide)
  have := h 6 (by decide) 7 (by decide) (by decide)
  omega

theorem pair_of_sparse (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hu : u ∈ ({3,4,6,7} : Finset ℕ))
    (hne : t ≠ u) (hts : (largeMarks n j t).card ≤ 3) (hus : (largeMarks n j u).card ≤ 3) :
    IsolatedPair P n j := by
  obtain ⟨s,hs,h1,_⟩ := singular_row P hij hj hbad hr hc ht hts
  obtain ⟨v,hv,h2,_⟩ := singular_row P hij hj hbad hr hc hu hus
  exact isolate P hij hj hbad hr hc ht hs hu hv (fun h => hne (congrArg Prod.fst h)) h1 h2

theorem thirteen_pair (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (he : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) :
    ∃ P : Poly, SmallCurve P n j ∧ IsolatedPair P n j ∧
      ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s ∈ marks n j t, P.val t s = 0 := by
  obtain ⟨P,hk,hl,hp,hf,hg⟩ := free_curve hij hj hbad hr he
  have hc : SmallCurve P n j := by
    refine ⟨hk,hl,hp,?_⟩
    intro t ht s hs
    obtain ⟨hm,hbig⟩ := mem_filter.mp hs
    exact hg t ht s (mark_le hij hj hbad ht hm) hbig
  obtain ⟨t,ht,u,hu,hne,h1,h2⟩ := two_sparse (a:=2) (f:=fun t => (marks n j t).card)
    (fun t ht => (free_shape hij hj hbad hr he t ht).1) he.le
  exact ⟨P,hc,pair_of_sparse P hij hj hbad hr hc ht hu hne
    ((card_filter_le _ _).trans h1) ((card_filter_le _ _).trans h2),hf⟩

end Erdos699.Peaks.Eight.Solo
