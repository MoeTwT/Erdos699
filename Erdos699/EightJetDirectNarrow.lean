module

public import Erdos699.EightJetDirectNarrowRule
public import Erdos699.EightJetRimCenterSix
public import Erdos699.EightJetNarrow206172Price
public import Erdos699.EightJetNarrow216066707176Price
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

/-! # Two marks on row two and five on row six imply six on row seven -/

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

private theorem direct_core_closed : ∀ g ∈ narrowCore, blockedThree 2 n j g := by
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

theorem no_sparse_three (h2 : (strongMarks n j 2).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ 5) (h7 : (strongMarks n j 7).card ≤ 5) : False :=
  narrow_direct_reduction hij hj hbad hr (required_six hij hj hbad hr)
    (direct_core_closed hij hj hbad hr) h2 h6 h7

theorem no_sparse_four_via_three (h2 : (strongMarks n j 2).card ≤ 2)
    (_h5 : (strongMarks n j 5).card ≤ 2) (h6 : (strongMarks n j 6).card ≤ 5)
    (h7 : (strongMarks n j 7).card ≤ 5) : False :=
  no_sparse_three hij hj hbad hr h2 h6 h7

theorem six_on_seven (h2 : (strongMarks n j 2).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ 5) : 6 ≤ (strongMarks n j 7).card :=
  Nat.le_of_not_lt fun h => no_sparse_three hij hj hbad hr h2 h6 (Nat.le_of_lt_succ h)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
