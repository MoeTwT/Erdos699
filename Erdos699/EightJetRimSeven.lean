module

public import Erdos699.EightJetRimLeft
public import Erdos699.EightJetRimRight
public import Erdos699.EightJetRimSecond
public import Erdos699.EightJetRimOuter
public import Erdos699.EightJetRimFifth
public import Erdos699.EightJetRimRules

/-! # Fifth mark on row seven forced by simultaneous deficits -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem allRimBoth : ∀ g ∈ rimBoth, blocked n j g := by
  simp only [rimBoth,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closed62707176 hij hj hbad hr,
    closed717276 hij hj hbad hr,
    closed70717277 hij hj hbad hr,
    closed6170717677 hij hj hbad hr,
    closed70717577 hij hj hbad hr, fun _ => trivial⟩

private theorem allRimTwo : ∀ g ∈ rimTwo, blockedThree 2 n j g := by
  simp only [rimTwo,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closed206070717677 hij hj hbad hr,
    closed216070717677 hij hj hbad hr,
    closed226070717677 hij hj hbad hr, fun _ => trivial⟩

private theorem allRimFive : ∀ g ∈ rimFive, blockedThree 5 n j g := by
  simp only [rimFive,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closed52606670717677 hij hj hbad hr,
    closed50515455606670717677 hij hj hbad hr, fun _ => trivial⟩

theorem rimTwoSeven (ht : (strongMarks n j 2).card ≤ 2)
    (hu : (strongMarks n j 6).card ≤ 6) : 5 ≤ (strongMarks n j 7).card :=
  boundSevenTwo hij hj hbad hr (allRimBoth hij hj hbad hr) (allRimTwo hij hj hbad hr) ht hu

theorem rimFiveSeven (ht : (strongMarks n j 5).card ≤ 2)
    (hu : (strongMarks n j 6).card ≤ 5) : 5 ≤ (strongMarks n j 7).card :=
  boundSevenFive hij hj hbad hr (allRimBoth hij hj hbad hr) (allRimFive hij hj hbad hr) ht hu

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
