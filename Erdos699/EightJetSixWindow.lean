module

public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetStrongSeven
public import Erdos699.EightJetHoles1
public import Erdos699.EightJetHoles2
public import Erdos699.EightJetHoles3
import Mathlib.Data.Finset.Powerset

/-! # Possible positions of four strong marks on row six -/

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
   g616572]

private theorem windows :
    ∀ a ∈ powersetCard 4 (range 7), 3 ∈ a →
    ∀ b ∈ powersetCard 5 (range 8), 3 ∈ b → 4 ∈ b →
      (a = {1,2,3,4} ∨ a = {2,3,4,5}) ∨
      gaps.any (fun g => decide (allowed (g false) a b) || decide (allowed (g true) a b)) = true := by
  decide +kernel

private theorem centers :
    ∀ a ∈ powersetCard 4 (range 7), 3 ∈ a →
      ({2,3,4} : Finset ℕ) ⊆ a ∨
      gaps.any (fun g => decide (allowed (g false) a (range 8)) ||
        decide (allowed (g true) a (range 8))) = true := by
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
    fun _ => trivial⟩

private theorem no_window {b : Finset ℕ} (hb : strongMarks n j 7 ⊆ b)
    (hh : gaps.any (fun g => decide (allowed (g false) (strongMarks n j 6) b) ||
      decide (allowed (g true) (strongMarks n j 6) b)) = true) : False := by
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp hh
  have aux (u : Bool) (h : allowed (g u) (strongMarks n j 6) b) : False :=
    all_blocked hij hj hbad hr g hg u ⟨h.1,hb.trans h.2⟩
  rcases Bool.or_eq_true_iff.mp ht with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

theorem six_centers (h6 : (strongMarks n j 6).card = 4) :
    ({2,3,4} : Finset ℕ) ⊆ strongMarks n j 6 := by
  refine (centers _ (mem_powersetCard.mpr
    ⟨strong_sub_grid hij hj hbad (by decide : 6 < 8),h6⟩)
    (CentralSix.central hij hj hbad hr)).resolve_right ?_
  exact no_window hij hj hbad hr (strong_sub_grid hij hj hbad (by decide : 7 < 8))

theorem six_window (h6 : (strongMarks n j 6).card = 4) (h7 : (strongMarks n j 7).card ≤ 5) :
    strongMarks n j 6 = {1,2,3,4} ∨ strongMarks n j 6 = {2,3,4,5} := by
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) h7 (by decide)
  have h67 := CentralSeven.both hij hj hbad hr
  exact (windows _ (mem_powersetCard.mpr
    ⟨strong_sub_grid hij hj hbad (by decide : 6 < 8),h6⟩)
    (CentralSix.central hij hj hbad hr) b (mem_powersetCard.mpr ⟨hb',hb''⟩)
    (hb h67.1) (hb h67.2)).resolve_right (no_window hij hj hbad hr hb)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
