module

public import Erdos699.EightJetNarrowCover
public import Erdos699.EightJetNarrowExample
public import Erdos699.EightJetRimCenterSix
public import Erdos699.EightJetNarrow206172Price
public import Erdos699.EightJetNarrow216066707176Price
public import Erdos699.EightJetNarrow21526066707177Price
public import Erdos699.EightJetNarrow21516066707177Price
public import Erdos699.EightJetNarrow21606672Price
public import Erdos699.EightJetNarrow216065Price
public import Erdos699.EightJetNarrow216061Price
public import Erdos699.EightJetNarrow206566707177Price
public import Erdos699.EightJetNarrow20656676Price
public import Erdos699.EightJetNarrow206166707677Price
public import Erdos699.EightJetNarrow61657071Price
public import Erdos699.EightJetNarrow206066717677Price
public import Erdos699.EightJetNarrow206066707677Price
public import Erdos699.EightJetNarrow206066707177Price
public import Erdos699.EightJetNarrow206066707176Price
public import Erdos699.EightJetNarrow20606672Price
public import Erdos699.EightJetNarrow206065707177Price
public import Erdos699.EightJetNarrow20606576Price
public import Erdos699.EightJetNarrow206572Price
public import Erdos699.EightJetNarrow206061707677Price
public import Erdos699.EightJetNarrow2061707177Price
public import Erdos699.EightJetNarrow20617176Price
public import Erdos699.EightJetNarrow2075Price

/-! # A full second row or three strong marks on row five when the last two rows have at most five each -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem narrowCore_closed : ∀ g ∈ narrowCore, blockedThree 2 n j g := by
  simp only [narrowCore,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closedNarrow2075 hij hj hbad hr,
    closedNarrow216065 hij hj hbad hr,
    closedNarrow216061 hij hj hbad hr,
    closedNarrow206172 hij hj hbad hr,
    closedNarrow206572 hij hj hbad hr,
    closedNarrow21606672 hij hj hbad hr,
    closedNarrow61657071 hij hj hbad hr,
    closedNarrow20606672 hij hj hbad hr,
    closedNarrowOld hij hj hbad hr,
    closedNarrow20617176 hij hj hbad hr,
    closedNarrow20656676 hij hj hbad hr,
    closedNarrow20606576 hij hj hbad hr,
    closedNarrow2061707177 hij hj hbad hr,
    closedNarrow216066707176 hij hj hbad hr,
    closedNarrow206566707177 hij hj hbad hr,
    closedNarrow206166707677 hij hj hbad hr,
    closedNarrow206066717677 hij hj hbad hr,
    closedNarrow206066707677 hij hj hbad hr,
    closedNarrow206066707177 hij hj hbad hr,
    closedNarrow206066707176 hij hj hbad hr,
    closedNarrow206065707177 hij hj hbad hr,
    closedNarrow206061707677 hij hj hbad hr, fun _ => trivial⟩

private theorem narrowLast_closed : ∀ g ∈ narrowLast, blockedFour n j g := by
  simp only [narrowLast,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closedNarrow21526066707177 hij hj hbad hr,
    closedNarrow21516066707177 hij hj hbad hr,
    closedNarrowSample hij hj hbad hr, fun _ => trivial⟩

theorem no_sparse_four (h2 : (strongMarks n j 2).card ≤ 2)
    (h5 : (strongMarks n j 5).card ≤ 2) (h6 : (strongMarks n j 6).card ≤ 5)
    (h7 : (strongMarks n j 7).card ≤ 5) : False :=
  narrow_reduction hij hj hbad hr (required_six hij hj hbad hr)
    (narrowCore_closed hij hj hbad hr) (narrowLast_closed hij hj hbad hr) h2 h5 h6 h7

theorem two_or_five_of_small_last (h6 : (strongMarks n j 6).card ≤ 5)
    (h7 : (strongMarks n j 7).card ≤ 5) :
    (strongMarks n j 2).card = 3 ∨ 3 ≤ (strongMarks n j 5).card := by
  have h2 : (strongMarks n j 2).card ≤ 3 := by
    simpa using card_le_card (strong_sub_grid hij hj hbad (by decide : 2 < 8))
  by_cases hs : (strongMarks n j 2).card = 3
  · exact Or.inl hs
  right
  by_contra! hf
  exact no_sparse_four hij hj hbad hr (by omega) (by omega) h6 h7

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
