module

public import Erdos699.EightJetDirectNarrowPrice
public import Erdos699.EightJetNarrowRules
public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetStrongSeven
import all Erdos699.EightJetNarrowCover
import Mathlib.Data.Finset.Powerset

/-! # Discharge the last two configurations without a fifth-row bound -/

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

include hij hj hbad hr in
theorem narrow_direct_reduction (h64 : 2 ∈ strongMarks n j 6 ∧ 4 ∈ strongMarks n j 6)
    (hp : ∀ g ∈ narrowCore, blockedThree 2 n j g)
    (h2 : (strongMarks n j 2).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ 5) (h7 : (strongMarks n j 7).card ≤ 5) : False := by
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 2 < 8)) h2 (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) h6 (by decide)
  obtain ⟨c,hc,hc',hc''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) h7 (by decide)
  have h67 := CentralSeven.both hij hj hbad hr
  rcases narrow_cover a (mem_powersetCard.mpr ⟨ha',ha''⟩)
    b (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb h64.1) (hb (CentralSix.central hij hj hbad hr))
      (hb h64.2) c (mem_powersetCard.mpr ⟨hc',hc''⟩) (hc h67.1) (hc h67.2) with h|⟨rfl,rfl,hc7⟩
  · obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp h
    have aux (u : Bool) (hs : fitsThree 2 (g u) a b c) : False :=
      hp g hg u ⟨ha.trans hs.1, hb.trans hs.2.1, hc.trans hs.2.2⟩
    rcases Bool.or_eq_true_iff.mp ht with hs|hs
    · exact aux false (of_decide_eq_true hs)
    exact aux true (of_decide_eq_true hs)
  have aux (u : Bool) (h : fitsThree 2 (g216066707177 u) {0,2} {1,2,3,4,5} c) : False :=
    closed216066707177 hij hj hbad hr u ⟨ha.trans h.1, hb.trans h.2.1, hc.trans h.2.2⟩
  rcases hc7 with rfl|rfl
  · exact aux false (by decide +kernel)
  exact aux true (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
