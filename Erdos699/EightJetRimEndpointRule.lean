module

public import Erdos699.EightJetRimEndpointPrice
import all Erdos699.EightJetRimRules
import Mathlib.Data.Finset.Powerset

/-! # Six marks on row six force five on row seven, assuming the five rim exclusions -/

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

private theorem coverEndpoint :
    ∀ a ∈ powersetCard 6 (range 7), (0 ∉ a ∨ 6 ∉ a) →
      allowed (g6070717677 false) a {2,3,4,5} ∨
      allowed (g6070717677 true) a {2,3,4,5} := by
  decide +kernel

include hij hj hbad hr in
theorem boundSevenAtSix (hp : ∀ g ∈ rimBoth, blocked n j g)
    (hu : (strongMarks n j 6).card ≤ 6) : 5 ≤ (strongMarks n j 7).card := by
  by_contra! h7
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) hu (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) (Nat.le_of_lt_succ h7) (by decide)
  have hh := CentralSeven.both hij hj hbad hr
  have hf := (OuterSeven.flank hij hj hbad hr).imp (fun h => hb h) (fun h => hb h)
  have vai : a ∈ powersetCard 6 (range 7) := mem_powersetCard.mpr ⟨ha',ha''⟩
  rcases cover6 a vai (ha (CentralSix.central hij hj hbad hr)) b
      (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb hh.1) (hb hh.2) hf with hh'|⟨h0,rfl⟩
  · exact no_hit ha hb hp hh'
  rcases coverEndpoint a vai h0 with he|he
  · exact closed6070717677 hij hj hbad hr false ⟨ha.trans he.1, hb.trans he.2⟩
  exact closed6070717677 hij hj hbad hr true ⟨ha.trans he.1, hb.trans he.2⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
