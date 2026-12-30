module

public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetStrongSeven
public import Erdos699.EightJetHoles1
public import Erdos699.EightJetHoles3
import Mathlib.Data.Finset.Powerset

/-! # A cover for at most four strong sites on row six and at most six on row seven -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

def rise606165 (u : Bool) : Holes := if u then ({1,5,6},∅) else ({0,1,5},∅)

def rise60616672 (u : Bool) : Holes := if u then ({0,5,6},{5}) else ({0,1,6},{2})

def rise60616675 (u : Bool) : Holes := if u then ({0,5,6},{2}) else ({0,1,6},{5})

def rise60616671 (u : Bool) : Holes := if u then ({0,5,6},{6}) else ({0,1,6},{1})

def rise60616676 (u : Bool) : Holes := if u then ({0,5,6},{1}) else ({0,1,6},{6})

def rise6061667077 (u : Bool) : Holes := if u then ({0,5,6},{0,7}) else ({0,1,6},{0,7})

private def gapSeven : List (Bool → Holes) :=
  [g6162, g6164, g6264, g606266,
   rise606165, rise60616672, rise60616675,
   rise60616671, rise60616676, rise6061667077]

private theorem coverSeven :
    ∀ a ∈ powersetCard 4 (range 7), 3 ∈ a →
    ∀ b ∈ powersetCard 6 (range 8), 3 ∈ b → 4 ∈ b →
      gapSeven.any (fun g => decide (allowed (g false) a b) ||
        decide (allowed (g true) a b)) = true := by
  decide +kernel

include hij hj hbad hr

theorem seven_of_six_holes
    (ha : blocked n j rise606165)
    (hb : blocked n j rise60616672)
    (hc : blocked n j rise60616675)
    (hd : blocked n j rise60616671)
    (he : blocked n j rise60616676)
    (hf : blocked n j rise6061667077)
    (h6 : (strongMarks n j 6).card ≤ 4) : 7 ≤ (strongMarks n j 7).card := by
  have no : ∀ g ∈ gapSeven, blocked n j g := by
    simp only [gapSeven,List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨closed6162 hij hj hbad hr,closed6164 hij hj hbad hr,
      closed6264 hij hj hbad hr,closed606266 hij hj hbad hr,
      ha,hb,hc,hd,he,hf,fun _ => trivial⟩
  by_contra! h7
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) h6 (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) (Nat.le_of_lt_succ h7) (by decide)
  have h67 := CentralSeven.both hij hj hbad hr
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp (coverSeven a
    (mem_powersetCard.mpr ⟨ha',ha''⟩) (ha (CentralSix.central hij hj hbad hr)) b
    (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb h67.1) (hb h67.2))
  have aux (u : Bool) (h : allowed (g u) a b) : False :=
    no g hg u ⟨ha.trans h.1,hb.trans h.2⟩
  rcases Bool.or_eq_true_iff.mp ht with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
