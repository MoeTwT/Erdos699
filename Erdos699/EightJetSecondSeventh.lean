module

public import Erdos699.EightJetRimLeft
public import Erdos699.EightJetRimRight
public import Erdos699.EightJetRimOuter
public import Erdos699.EightJetDirect2070717677Price
public import Erdos699.EightJetDirect2170717677Price
public import Erdos699.EightJetStrongSeven
public import Erdos699.EightJetStrongFlankSeven
import Mathlib.Data.Finset.Powerset

/-! # Two marks on the second row force five on the seventh -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

private def directPairs : List (Bool → Holes) := [g717276,g70717277,g70717577]
private def directTriples : List (Bool → TripleHoles) := [gDirect2070717677,gDirect2170717677]

private theorem direct_cover :
    ∀ a ∈ powersetCard 2 (range 3), ∀ b ∈ powersetCard 4 (range 8),
      3 ∈ b → 4 ∈ b → (2 ∈ b ∨ 5 ∈ b) →
      directPairs.any (fun g => decide (allowed (g false) (range 7) b) ||
        decide (allowed (g true) (range 7) b)) = true ∨
      directTriples.any (fun g => decide (fitsThree 2 (g false) a (range 7) b) ||
        decide (fitsThree 2 (g true) a (range 7) b)) = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem second_seventh (h2 : (strongMarks n j 2).card ≤ 2) :
    5 ≤ (strongMarks n j 7).card := by
  by_contra! h7
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 2 < 8)) h2 (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) (Nat.le_of_lt_succ h7) (by decide)
  have h6 := strong_sub_grid hij hj hbad (by decide : 6 < 8)
  have hh := CentralSeven.both hij hj hbad hr
  have hf := (OuterSeven.flank hij hj hbad hr).imp (fun h => hb h) (fun h => hb h)
  rcases direct_cover a (mem_powersetCard.mpr ⟨ha',ha''⟩) b
      (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb hh.1) (hb hh.2) hf with h | h
  · have hp : ∀ g ∈ directPairs, blocked n j g := by
      simp only [directPairs,List.forall_mem_cons,List.not_mem_nil,false_implies]
      exact ⟨closed717276 hij hj hbad hr, closed70717277 hij hj hbad hr,
        closed70717577 hij hj hbad hr, fun _ => trivial⟩
    obtain ⟨g,hg,hh'⟩ := List.any_eq_true.mp h
    have aux (u : Bool) (h : allowed (g u) (range 7) b) : False :=
      hp g hg u ⟨h6.trans h.1, hb.trans h.2⟩
    rcases Bool.or_eq_true_iff.mp hh' with h | h
    · exact aux false (of_decide_eq_true h)
    exact aux true (of_decide_eq_true h)
  have ht : ∀ g ∈ directTriples, blockedThree 2 n j g := by
    simp only [directTriples,List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨closedDirect2070717677 hij hj hbad hr,
      closedDirect2170717677 hij hj hbad hr, fun _ => trivial⟩
  obtain ⟨g,hg,hh'⟩ := List.any_eq_true.mp h
  have aux (u : Bool) (h : fitsThree 2 (g u) a (range 7) b) : False :=
    ht g hg u ⟨ha.trans h.1, h6.trans h.2.1, hb.trans h.2.2⟩
  rcases Bool.or_eq_true_iff.mp hh' with h | h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
