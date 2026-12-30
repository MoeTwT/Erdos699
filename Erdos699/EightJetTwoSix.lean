module

public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetHoles1
public import Erdos699.EightJetHoles3
public import Erdos699.EightJetHoles62
import Mathlib.Data.Finset.Powerset

/-! # At most two strong marks on row two force five on row six -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 8000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

private def gaps62 : List (Bool → Holes) :=
  [g6162, g6164, g6264, g606266, g606165, g21606166, g22606166, g20606166]

private theorem cover62 :
    ∀ a ∈ powersetCard 4 (range 7), 3 ∈ a →
    ∀ b ∈ powersetCard 2 (range 3),
      gaps62.any (fun g => decide (compatible 2 (g false) a b) ||
        decide (compatible 2 (g true) a b)) = true := by
  decide +kernel

include hij hj hbad hr

private theorem all_forbidden62 : ∀ g ∈ gaps62, forbidden 2 n j g := by
  simp only [gaps62,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨forbidden_of_six hij hj hbad 2 (by intro u; cases u <;> rfl) (closed6162 hij hj hbad hr),
    forbidden_of_six hij hj hbad 2 (by intro u; cases u <;> rfl) (closed6164 hij hj hbad hr),
    forbidden_of_six hij hj hbad 2 (by intro u; cases u <;> rfl) (closed6264 hij hj hbad hr),
    forbidden_of_six hij hj hbad 2 (by intro u; cases u <;> rfl) (closed606266 hij hj hbad hr),
    closed606165 hij hj hbad hr, closed21606166 hij hj hbad hr,
    closed22606166 hij hj hbad hr, closed20606166 hij hj hbad hr, fun _ => trivial⟩

theorem two_six (h2 : (strongMarks n j 2).card ≤ 2) : 5 ≤ (strongMarks n j 6).card := by
  by_contra! h6
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) (Nat.le_of_lt_succ h6) (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 2 < 8)) h2 (by decide)
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp (cover62 a
    (mem_powersetCard.mpr ⟨ha',ha''⟩) (ha (CentralSix.central hij hj hbad hr)) b
    (mem_powersetCard.mpr ⟨hb',hb''⟩))
  have aux (u : Bool) (h : compatible 2 (g u) a b) : False :=
    all_forbidden62 hij hj hbad hr g hg u ⟨ha.trans h.1,hb.trans h.2⟩
  rcases Bool.or_eq_true_iff.mp ht with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
