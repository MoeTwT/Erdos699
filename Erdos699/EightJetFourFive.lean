module

public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetStrongSeven
public import Erdos699.EightJetHoles1
public import Erdos699.EightJetHoles2
public import Erdos699.EightJetHoles3
public import Erdos699.EightJetHoles4
import Mathlib.Data.Finset.Powerset

/-! # Four strong marks in row six force six strong marks in row seven -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

private def gaps : List (Bool → Holes) :=
  [g6162,
   g6164,
   g6264,
   g606165707677,
   g606166707176,
   g606166707177,
   g606166717677,
   g606266,
   g60616571,
   g616572,
   g606166707677,
   g60616672,
   g60616675]

private theorem cover :
    ∀ a ∈ powersetCard 4 (range 7), 3 ∈ a →
    ∀ b ∈ powersetCard 5 (range 8), 3 ∈ b → 4 ∈ b →
      gaps.any (fun g => decide (allowed (g false) a b) || decide (allowed (g true) a b)) = true := by
  decide +kernel

include hij hj hbad hr

private theorem all_blocked : ∀ g ∈ gaps, blocked n j g := by
  simp only [gaps,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨closed6162 hij hj hbad hr,
    closed6164 hij hj hbad hr,
    closed6264 hij hj hbad hr,
    closed606165707677 hij hj hbad hr,
    closed606166707176 hij hj hbad hr,
    closed606166707177 hij hj hbad hr,
    closed606166717677 hij hj hbad hr,
    closed606266 hij hj hbad hr,
    closed60616571 hij hj hbad hr,
    closed616572 hij hj hbad hr,
    closed606166707677 hij hj hbad hr,
    closed60616672 hij hj hbad hr,
    closed60616675 hij hj hbad hr, fun _ => trivial⟩

theorem six_seven (h6 : (strongMarks n j 6).card ≤ 4) : 6 ≤ (strongMarks n j 7).card := by
  by_contra! h7
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) h6 (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) (Nat.le_of_lt_succ h7) (by decide)
  have h67 := CentralSeven.both hij hj hbad hr
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp (cover a
    (mem_powersetCard.mpr ⟨ha',ha''⟩) (ha (CentralSix.central hij hj hbad hr)) b
    (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb h67.1) (hb h67.2))
  have aux (u : Bool) (h : allowed (g u) a b) : False :=
    all_blocked hij hj hbad hr g hg u ⟨ha.trans h.1,hb.trans h.2⟩
  rcases Bool.or_eq_true_iff.mp ht with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
