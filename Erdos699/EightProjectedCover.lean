module

public import Erdos699.EightProjectedCost
import Mathlib.Tactic.Linarith

/-!
# Candidate triples on rows six and seven

A small set of projections covers all but the middle triples and two
further triples in each row. The cost check uses only the omitted row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Nine Slots Finset Solo ShortSpan TwentyThree Projected
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

namespace Projected

private def s600 : Plan := ⟨[18, 15, 12, 13, 10, 7, 11, 6],[7, 6, 3, 2],[7, 6, 3, 3]⟩
private def s610 : Plan := ⟨[18, 15, 12, 13, 10, 7, 11, 6],[7, 6, 3, 3],[7, 6, 3, 2]⟩
private def s620 : Plan := ⟨[11, 9, 7, 9, 7, 4, 8, 4],[4, 4, 3, 0],[4, 3, 1, 0]⟩
private def s630 : Plan := ⟨[11, 9, 7, 9, 7, 4, 8, 4],[4, 3, 1, 0],[4, 4, 3, 0]⟩
private def s640 : Plan := ⟨[12, 10, 7, 9, 7, 4, 8, 4],[4, 4, 3, 0],[4, 3, 2, 0]⟩
private def s650 : Plan := ⟨[12, 10, 7, 9, 7, 4, 8, 4],[4, 3, 2, 0],[4, 4, 3, 0]⟩
private def s660 : Plan := ⟨[14, 12, 9, 11, 9, 5, 9, 5],[6, 5, 4, 3],[5, 3, 1, 1]⟩
private def s670 : Plan := ⟨[14, 12, 9, 11, 9, 5, 9, 5],[5, 3, 1, 1],[6, 5, 4, 3]⟩

private theorem coverage6 : ∀ V ∈ (range 7).powersetCard 3,
    (V = {1,3,4} ∨ V = {2,3,5} ∨ V = {2,3,4}) ∨
    (s600.cost 6 V ≤ 169) ∨
    (s610.cost 6 V ≤ 169) ∨
    (s620.cost 6 V ≤ 169) ∨
    (s630.cost 6 V ≤ 169) ∨
    (s640.cost 6 V ≤ 169) ∨
    (s650.cost 6 V ≤ 169) ∨
    (s660.cost 6 V ≤ 169) ∨
    (s670.cost 6 V ≤ 169) := by
  decide +kernel

private theorem masks6 (x : Quad)
    (hL : Quad.LE ⟨593500,616200,561400,622700⟩ x)
    (hU : x.LE ⟨800899,820199,833899,844599⟩)
    (hs : x.sum ≤ 2878000) (hw : 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185900000)
    (U : Finset ℕ) (hT : U ⊆ range 7) (hk : U.card = 3)
    (hp : ∀ w : Plan, w.cost 6 U ≤ 169 →
        w.need 6 U.card ≤ w.r 5*x.a + w.r 1*x.b + w.r 0*x.c + w.r 2*x.d) : U = {1,3,4} ∨ U = {2,3,5} ∨ U = {2,3,4} := by
  have h := coverage6 U (mem_powersetCard.mpr ⟨hT,hk⟩)
  simp only [Quad.sum] at hs
  obtain ⟨ha,hb,hc,hd⟩ := hL
  obtain ⟨ha',hb',hc',hd'⟩ := hU
  rcases h with h|h0|h0|h0|h0|h0|h0|h0|h0
  · exact h
  · have g0 := hp s600 h0
    rw [hk] at g0
    change 37910994 ≤ 7*x.a + 15*x.b + 18*x.c + 12*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s610 h0
    rw [hk] at g0
    change 37910994 ≤ 7*x.a + 15*x.b + 18*x.c + 12*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s620 h0
    rw [hk] at g0
    change 22935360 ≤ 4*x.a + 9*x.b + 11*x.c + 7*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s630 h0
    rw [hk] at g0
    change 22935360 ≤ 4*x.a + 9*x.b + 11*x.c + 7*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s640 h0
    rw [hk] at g0
    change 23935338 ≤ 4*x.a + 10*x.b + 12*x.c + 7*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s650 h0
    rw [hk] at g0
    change 23935338 ≤ 4*x.a + 10*x.b + 12*x.c + 7*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s660 h0
    rw [hk] at g0
    change 28927192 ≤ 5*x.a + 12*x.b + 14*x.c + 9*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]
  · have g0 := hp s670 h0
    rw [hk] at g0
    change 28927192 ≤ 5*x.a + 12*x.b + 14*x.c + 9*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,g0]

theorem six_list {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (he : (rowPoints n j 6).card = 3) :
    strongMarks n j 6 = {1,3,4} ∨
    strongMarks n j 6 = {2,3,5} ∨
    strongMarks n j 6 = {2,3,4} := by
  have hu : 6 ∈ frees := by decide
  have ht : strongMarks n j 6 ⊆ range 7 := fun _ hs => mem_range.mpr
    (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad (by decide : 6 < 8) (mem_filter.mp hs).1))
  rw [rowPoints_card] at he
  obtain ⟨hl,hh,_⟩ := peak_limits hij hj hbad hr
  obtain ⟨hs,hw⟩ := PeakBoundary.tight5102 hij hj hbad hr
  exact masks6 (levels n) hl hh hs hw _ ht he (plan_bound hij hj hbad hr hu rfl)

private def s700 : Plan := ⟨[15, 12, 10, 11, 9, 6, 6, 9],[6, 5, 4, 3],[5, 4, 3, 0]⟩
private def s701 : Plan := ⟨[9, 8, 5, 8, 6, 3, 4, 7],[3, 2, 2, 1],[3, 2, 2, 0]⟩
private def s702 : Plan := ⟨[15, 13, 10, 11, 9, 5, 6, 8],[6, 4, 4, 2],[6, 4, 3, 0]⟩
private def s710 : Plan := ⟨[15, 12, 10, 11, 9, 6, 6, 9],[5, 4, 3, 0],[6, 5, 4, 3]⟩
private def s711 : Plan := ⟨[9, 8, 5, 8, 6, 3, 4, 7],[3, 2, 2, 0],[3, 2, 2, 1]⟩
private def s712 : Plan := ⟨[15, 13, 10, 11, 9, 5, 6, 8],[6, 4, 3, 0],[6, 4, 4, 2]⟩
private def s720 : Plan := ⟨[12, 10, 7, 9, 7, 4, 5, 8],[5, 3, 1, 2],[4, 3, 1, 2]⟩
private def s730 : Plan := ⟨[12, 10, 7, 9, 7, 4, 5, 8],[4, 3, 1, 2],[5, 3, 1, 2]⟩

private theorem coverage7 : ∀ V ∈ (range 8).powersetCard 3,
    (V = {1,3,4} ∨ V = {3,4,6} ∨ V = {2,3,4} ∨ V = {3,4,5}) ∨
    (s700.cost 7 V ≤ 169 ∧ s701.cost 7 V ≤ 169 ∧ s702.cost 7 V ≤ 169) ∨
    (s710.cost 7 V ≤ 169 ∧ s711.cost 7 V ≤ 169 ∧ s712.cost 7 V ≤ 169) ∨
    (s720.cost 7 V ≤ 169) ∨
    (s730.cost 7 V ≤ 169) := by
  decide +kernel

private theorem masks7 (x : Quad)
    (hL : Quad.LE ⟨593500,616200,561400,622700⟩ x)
    (hU : x.LE ⟨800899,820199,833899,844599⟩)
    (hw : 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185900000)
    (U : Finset ℕ) (hT : U ⊆ range 8) (hk : U.card = 3)
    (hp : ∀ w : Plan, w.cost 7 U ≤ 169 →
        w.need 7 U.card ≤ w.r 5*x.a + w.r 1*x.b + w.r 0*x.c + w.r 2*x.d) : U = {1,3,4} ∨ U = {3,4,6} ∨ U = {2,3,4} ∨ U = {3,4,5} := by
  have h := coverage7 U (mem_powersetCard.mpr ⟨hT,hk⟩)
  obtain ⟨ha,hb,hc,hd⟩ := hL
  obtain ⟨ha',hb',hc',hd'⟩ := hU
  rcases h with h|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|h0|h0
  · exact h
  · have g0 := hp s700 h0
    rw [hk] at g0
    change 30909148 ≤ 6*x.a + 12*x.b + 15*x.c + 10*x.d at g0
    have g1 := hp s701 h1
    rw [hk] at g1
    change 17929458 ≤ 3*x.a + 8*x.b + 9*x.c + 5*x.d at g1
    have g2 := hp s702 h2
    rw [hk] at g2
    change 30919160 ≤ 5*x.a + 13*x.b + 15*x.c + 10*x.d at g2
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hw,g0,g1,g2]
  · have g0 := hp s710 h0
    rw [hk] at g0
    change 30909148 ≤ 6*x.a + 12*x.b + 15*x.c + 10*x.d at g0
    have g1 := hp s711 h1
    rw [hk] at g1
    change 17929458 ≤ 3*x.a + 8*x.b + 9*x.c + 5*x.d at g1
    have g2 := hp s712 h2
    rw [hk] at g2
    change 30919160 ≤ 5*x.a + 13*x.b + 15*x.c + 10*x.d at g2
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hw,g0,g1,g2]
  · have g0 := hp s720 h0
    rw [hk] at g0
    change 23919326 ≤ 4*x.a + 10*x.b + 12*x.c + 7*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hw,g0]
  · have g0 := hp s730 h0
    rw [hk] at g0
    change 23919326 ≤ 4*x.a + 10*x.b + 12*x.c + 7*x.d at g0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hw,g0]

theorem seven_list {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (he : (rowPoints n j 7).card = 3) :
    strongMarks n j 7 = {1,3,4} ∨
    strongMarks n j 7 = {3,4,6} ∨
    strongMarks n j 7 = {2,3,4} ∨
    strongMarks n j 7 = {3,4,5} := by
  have hu : 7 ∈ frees := by decide
  have ht : strongMarks n j 7 ⊆ range 8 := fun _ hs => mem_range.mpr
    (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad (by decide : 7 < 8) (mem_filter.mp hs).1))
  rw [rowPoints_card] at he
  obtain ⟨hl,hh,_⟩ := peak_limits hij hj hbad hr
  obtain ⟨_,hw⟩ := PeakBoundary.tight5102 hij hj hbad hr
  exact masks7 (levels n) hl hh hw _ ht he (plan_bound hij hj hbad hr hu rfl)

end Projected

end Erdos699.Peaks.Eight.Quint.TwentyFive
