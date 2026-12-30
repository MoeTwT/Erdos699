module

public import Erdos699.EightJetThreeRows
public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetStrongSeven
public import Erdos699.EightJetStrongFlankSeven
import Mathlib.Data.Finset.Powerset

/-! # Counting strong marks on the last two rows using forbidden subsets -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def test62707176 (u : Bool) : Holes := if u then ({4},{1,6,7}) else ({2},{0,1,6})
def test717276 (u : Bool) : Holes := if u then (∅,{1,5,6}) else (∅,{1,2,6})
def test70717277 (u : Bool) : Holes := if u then (∅,{0,5,6,7}) else (∅,{0,1,2,7})
def test6170717677 (u : Bool) : Holes := if u then ({5},{0,1,6,7}) else ({1},{0,1,6,7})
def test70717577 (u : Bool) : Holes := if u then (∅,{0,2,6,7}) else (∅,{0,1,5,7})
def test206070717677 (u : Bool) : TripleHoles := if u then ({2},{6},{0,1,6,7}) else ({0},{0},{0,1,6,7})
def test216070717677 (u : Bool) : TripleHoles := if u then ({1},{6},{0,1,6,7}) else ({1},{0},{0,1,6,7})
def test226070717677 (u : Bool) : TripleHoles := if u then ({0},{6},{0,1,6,7}) else ({2},{0},{0,1,6,7})
def test52606670717677 (u : Bool) : TripleHoles := if u then ({3},{0,6},{0,1,6,7}) else ({2},{0,6},{0,1,6,7})
def test50515455606670717677 (u : Bool) : TripleHoles := if u then ({0,1,4,5},{0,6},{0,1,6,7}) else ({0,1,4,5},{0,6},{0,1,6,7})

def rimBoth : List (Bool → Holes) := [test62707176, test717276, test70717277, test6170717677, test70717577]
def rimTwo : List (Bool → TripleHoles) := [test206070717677, test216070717677, test226070717677]
def rimFive : List (Bool → TripleHoles) := [test52606670717677, test50515455606670717677]

private def hit (a b : Finset ℕ) : Bool :=
  rimBoth.any fun g => decide (allowed (g false) a b) || decide (allowed (g true) a b)

private theorem cover6 :
    ∀ a ∈ powersetCard 6 (range 7), 3 ∈ a →
    ∀ b ∈ powersetCard 4 (range 8), 3 ∈ b → 4 ∈ b → (2 ∈ b ∨ 5 ∈ b) →
      hit a b = true ∨ ((0 ∉ a ∨ 6 ∉ a) ∧ b = {2,3,4,5}) := by
  decide +kernel

private theorem cover5 :
    ∀ a ∈ powersetCard 5 (range 7), 3 ∈ a →
    ∀ b ∈ powersetCard 4 (range 8), 3 ∈ b → 4 ∈ b → (2 ∈ b ∨ 5 ∈ b) →
      hit a b = true ∨ (0 ∉ a ∧ 6 ∉ a ∧ b = {2,3,4,5}) := by
  decide +kernel

private theorem cover2 :
    ∀ a ∈ powersetCard 2 (range 3), ∀ b ∈ powersetCard 6 (range 7),
      (0 ∉ b ∨ 6 ∉ b) →
      rimTwo.any (fun g => decide (fitsThree 2 (g false) a b {2,3,4,5}) ||
        decide (fitsThree 2 (g true) a b {2,3,4,5})) = true := by
  decide +kernel

private theorem coverRow5 :
    ∀ a ∈ powersetCard 2 (range 6), ∀ b ∈ powersetCard 5 (range 7),
      0 ∉ b → 6 ∉ b →
      rimFive.any (fun g => decide (fitsThree 5 (g false) a b {2,3,4,5}) ||
        decide (fitsThree 5 (g true) a b {2,3,4,5})) = true := by
  decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hp : ∀ g ∈ rimBoth, blocked n j g)

private theorem no_hit {a b : Finset ℕ} (ha : strongMarks n j 6 ⊆ a)
    (hb : strongMarks n j 7 ⊆ b) (hc : ∀ g ∈ rimBoth, blocked n j g)
    (h : hit a b = true) : False := by
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp h
  have aux (u : Bool) (hh : allowed (g u) a b) : False :=
    hc g hg u ⟨ha.trans hh.1, hb.trans hh.2⟩
  rcases Bool.or_eq_true_iff.mp ht with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

include hij hj hbad hr hp

theorem boundSevenTwo (hs : ∀ g ∈ rimTwo, blockedThree 2 n j g)
    (ht : (strongMarks n j 2).card ≤ 2) (hu : (strongMarks n j 6).card ≤ 6) :
    5 ≤ (strongMarks n j 7).card := by
  by_contra! h7
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) hu (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) (Nat.le_of_lt_succ h7) (by decide)
  obtain ⟨c,hc,hc',hc''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 2 < 8)) ht (by decide)
  have hh := CentralSeven.both hij hj hbad hr
  have hf := (OuterSeven.flank hij hj hbad hr).imp (fun h => hb h) (fun h => hb h)
  have vai : a ∈ powersetCard 6 (range 7) := mem_powersetCard.mpr ⟨ha',ha''⟩
  rcases cover6 a vai (ha (CentralSix.central hij hj hbad hr)) b
      (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb hh.1) (hb hh.2) hf with hh'|⟨h0,rfl⟩
  · exact no_hit ha hb hp hh'
  obtain ⟨g,hg,hg'⟩ := List.any_eq_true.mp (cover2 c
    (mem_powersetCard.mpr ⟨hc',hc''⟩) a vai h0)
  have aux (u : Bool) (h : fitsThree 2 (g u) c a {2,3,4,5}) : False :=
    hs g hg u ⟨hc.trans h.1, ha.trans h.2.1, hb.trans h.2.2⟩
  rcases Bool.or_eq_true_iff.mp hg' with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

theorem boundSevenFive (hs : ∀ g ∈ rimFive, blockedThree 5 n j g)
    (ht : (strongMarks n j 5).card ≤ 2) (hu : (strongMarks n j 6).card ≤ 5) :
    5 ≤ (strongMarks n j 7).card := by
  by_contra! h7
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) hu (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) (Nat.le_of_lt_succ h7) (by decide)
  obtain ⟨c,hc,hc',hc''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 5 < 8)) ht (by decide)
  have hh := CentralSeven.both hij hj hbad hr
  have hf := (OuterSeven.flank hij hj hbad hr).imp (fun h => hb h) (fun h => hb h)
  have vai : a ∈ powersetCard 5 (range 7) := mem_powersetCard.mpr ⟨ha',ha''⟩
  rcases cover5 a vai (ha (CentralSix.central hij hj hbad hr)) b
      (mem_powersetCard.mpr ⟨hb',hb''⟩) (hb hh.1) (hb hh.2) hf with hh'|⟨h0,h1,rfl⟩
  · exact no_hit ha hb hp hh'
  obtain ⟨g,hg,hg'⟩ := List.any_eq_true.mp (coverRow5 c
    (mem_powersetCard.mpr ⟨hc',hc''⟩) a vai h0 h1)
  have aux (u : Bool) (h : fitsThree 5 (g u) c a {2,3,4,5}) : False :=
    hs g hg u ⟨hc.trans h.1, ha.trans h.2.1, hb.trans h.2.2⟩
  rcases Bool.or_eq_true_iff.mp hg' with h|h
  · exact aux false (of_decide_eq_true h)
  exact aux true (of_decide_eq_true h)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
