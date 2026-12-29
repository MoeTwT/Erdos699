module

public import Erdos699.EightProjectedCost
import Mathlib.Tactic.Linarith

/-!
# Four strong marks on row four

There are ten possible triples. In each case one or two degree
seventeen interpolation systems yield lower bounds on the four prime
power peaks. They contradict the previously established upper bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Nine Slots Finset Solo ShortSpan TwentyThree Projected
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

private theorem not_triple (x : Quad)
    (hL : Quad.LE ⟨593500,616200,561400,622700⟩ x)
    (hU : x.LE ⟨800899,820199,833899,844599⟩)
    (hs : x.sum ≤ 2878000) (hw : 33*x.a + 77*x.b + 91*x.c + 58*x.d ≤ 185900000)
    (U : Finset ℕ) (hT : U ⊆ range 5) (hk : U.card = 3)
    (hp : ∀ w : Plan, w.cost 4 U ≤ 169 →
        w.need 4 U.card ≤ w.r 5*x.a + w.r 1*x.b + w.r 0*x.c + w.r 2*x.d) : False := by
  have hall : ∀ V ∈ (range 5).powersetCard 3,
      V = {0,1,2} ∨
      V = {0,1,3} ∨
      V = {0,1,4} ∨
      V = {0,2,3} ∨
      V = {0,2,4} ∨
      V = {0,3,4} ∨
      V = {1,2,3} ∨
      V = {1,2,4} ∨
      V = {1,3,4} ∨
      V = {2,3,4} := by decide +kernel
  have h := hall U (mem_powersetCard.mpr ⟨hT,hk⟩)
  clear hall hT hk
  simp only [Quad.sum] at hs
  obtain ⟨ha,hb,hc,hd⟩ := hL
  obtain ⟨ha',hb',hc',hd'⟩ := hU
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h0 := hp ⟨[19, 16, 14, 14, 15, 8, 8, 7],[9, 7, 5, 2],[7, 5, 5, 3]⟩ (by decide +kernel)
    change 40938892 ≤ 8*x.a + 16*x.b + 19*x.c + 14*x.d at h0
    have h1 := hp ⟨[15, 11, 9, 10, 11, 5, 6, 5],[6, 4, 3, 0],[5, 3, 3, 2]⟩ (by decide +kernel)
    change 28955216 ≤ 5*x.a + 11*x.b + 15*x.c + 9*x.d at h1
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0,h1]
  · have h0 := hp ⟨[15, 12, 10, 11, 12, 6, 6, 5],[6, 5, 2, 2],[5, 5, 2, 2]⟩ (by decide +kernel)
    change 30951160 ≤ 6*x.a + 12*x.b + 15*x.c + 10*x.d at h0
    have h1 := hp ⟨[12, 9, 5, 7, 9, 3, 4, 4],[4, 3, 0, 1],[3, 3, 0, 1]⟩ (by decide +kernel)
    change 20963428 ≤ 3*x.a + 9*x.b + 12*x.c + 5*x.d at h1
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0,h1]
  · have h0 := hp ⟨[11, 9, 7, 8, 9, 3, 4, 4],[4, 3, 1, 0],[4, 2, 1, 1]⟩ (by decide +kernel)
    change 21963406 ≤ 3*x.a + 9*x.b + 11*x.c + 7*x.d at h0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0]
  · have h0 := hp ⟨[15, 13, 10, 11, 12, 5, 6, 5],[7, 4, 4, 2],[5, 4, 3, 0]⟩ (by decide +kernel)
    change 30951160 ≤ 5*x.a + 13*x.b + 15*x.c + 10*x.d at h0
    have h1 := hp ⟨[17, 12, 10, 11, 12, 5, 6, 5],[7, 4, 4, 2],[5, 4, 3, 0]⟩ (by decide +kernel)
    change 31951150 ≤ 5*x.a + 12*x.b + 17*x.c + 10*x.d at h1
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0,h1]
  · have h0 := hp ⟨[11, 9, 7, 8, 9, 3, 4, 4],[4, 2, 2, 0],[4, 2, 2, 0]⟩ (by decide +kernel)
    change 21963406 ≤ 3*x.a + 9*x.b + 11*x.c + 7*x.d at h0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0]
  · have h0 := hp ⟨[11, 9, 7, 8, 9, 3, 4, 4],[4, 2, 1, 1],[4, 3, 1, 0]⟩ (by decide +kernel)
    change 21963406 ≤ 3*x.a + 9*x.b + 11*x.c + 7*x.d at h0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0]
  · have h0 := hp ⟨[26, 22, 18, 19, 19, 10, 11, 9],[10, 9, 7, 5],[10, 9, 7, 5]⟩ (by decide +kernel)
    change 54922524 ≤ 10*x.a + 22*x.b + 26*x.c + 18*x.d at h0
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0]
  · have h0 := hp ⟨[15, 13, 10, 11, 12, 5, 6, 5],[5, 4, 3, 0],[7, 4, 4, 2]⟩ (by decide +kernel)
    change 30951160 ≤ 5*x.a + 13*x.b + 15*x.c + 10*x.d at h0
    have h1 := hp ⟨[17, 12, 10, 11, 12, 5, 6, 5],[5, 4, 3, 0],[7, 4, 4, 2]⟩ (by decide +kernel)
    change 31951150 ≤ 5*x.a + 12*x.b + 17*x.c + 10*x.d at h1
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0,h1]
  · have h0 := hp ⟨[15, 12, 10, 11, 12, 6, 6, 5],[5, 5, 2, 2],[6, 5, 2, 2]⟩ (by decide +kernel)
    change 30951160 ≤ 6*x.a + 12*x.b + 15*x.c + 10*x.d at h0
    have h1 := hp ⟨[12, 9, 5, 7, 9, 3, 4, 4],[3, 3, 0, 1],[4, 3, 0, 1]⟩ (by decide +kernel)
    change 20963428 ≤ 3*x.a + 9*x.b + 12*x.c + 5*x.d at h1
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0,h1]
  · have h0 := hp ⟨[19, 16, 14, 14, 15, 8, 8, 7],[7, 5, 5, 3],[9, 7, 5, 2]⟩ (by decide +kernel)
    change 40938892 ≤ 8*x.a + 16*x.b + 19*x.c + 14*x.d at h0
    have h1 := hp ⟨[15, 11, 9, 10, 11, 5, 6, 5],[5, 3, 3, 2],[6, 4, 3, 0]⟩ (by decide +kernel)
    change 28955216 ≤ 5*x.a + 11*x.b + 15*x.c + 9*x.d at h1
    linarith only [ha,hb,hc,hd,ha',hb',hc',hd',hs,hw,h0,h1]

theorem row_four {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    4 ≤ (rowPoints n j 4).card := by
  have hu : 4 ∈ frees := by decide
  have h3 := three_each hij hj hbad hr hu
  by_contra! h
  have ht : strongMarks n j 4 ⊆ range 5 := fun _ hs => mem_range.mpr
    (Nat.lt_succ_of_le (Quartic025.mark_le hij hj hbad (by decide : 4 < 8) (mem_filter.mp hs).1))
  have hk : (strongMarks n j 4).card = 3 := by rw [← rowPoints_card];omega
  obtain ⟨hl,hh,_⟩ := peak_limits hij hj hbad hr
  obtain ⟨hs,hw⟩ := PeakBoundary.tight5102 hij hj hbad hr
  exact not_triple (levels n) hl hh hs hw _ ht hk (plan_bound hij hj hbad hr hu rfl)

end Erdos699.Peaks.Eight.Quint.TwentyFive
