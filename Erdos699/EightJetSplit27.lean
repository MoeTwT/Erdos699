module

public import Erdos699.EightJetNarrow
public import Erdos699.EightJetRimCenterSix
public import Erdos699.EightJetRimLeft
public import Erdos699.EightJetStrongSix
public import Erdos699.EightJetStrongSeven
public import Erdos699.EightJetStrongFlankSeven
import Mathlib.Data.Finset.Powerset

/-! # Conditional cover of the remaining three shapes with 27 strong marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
open Finset Nine Solo ShortSpan TwentyThree Geo Slots PeakBoundary JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

def gLater205051525566707677 (u : Bool) : FourHoles := if u then ({0,3,4,5},{2},{0},{0,1,7}) else ({0,1,2,5},{0},{6},{0,6,7})
def gLater2050515255667177 (u : Bool) : FourHoles := if u then ({0,3,4,5},{2},{0},{0,6}) else ({0,1,2,5},{0},{6},{1,7})
def gLater20505152606670 (u : Bool) : FourHoles := if u then ({3,4,5},{2},{0,6},{7}) else ({0,1,2},{0},{0,6},{0})
def gLater20505152606676 (u : Bool) : FourHoles := if u then ({3,4,5},{2},{0,6},{1}) else ({0,1,2},{0},{0,6},{6})
def gLater20505152607076 (u : Bool) : FourHoles := if u then ({3,4,5},{2},{6},{1,7}) else ({0,1,2},{0},{0},{0,6})
def gLater2050515265 (u : Bool) : FourHoles := if u then ({3,4,5},{2},{1},∅) else ({0,1,2},{0},{5},∅)
def gLater20505153 (u : Bool) : FourHoles := if u then ({2,4,5},{2},∅,∅) else ({0,1,3},{0},∅,∅)
def gLater2050515455606670 (u : Bool) : FourHoles := if u then ({0,1,4,5},{2},{0,6},{7}) else ({0,1,4,5},{0},{0,6},{0})
def gLater20505154556076 (u : Bool) : FourHoles := if u then ({0,1,4,5},{2},{6},{1}) else ({0,1,4,5},{0},{0},{6})
def gLater205051545566707177 (u : Bool) : FourHoles := if u then ({0,1,4,5},{2},{0},{0,6,7}) else ({0,1,4,5},{0},{6},{0,1,7})
def gLater2050515455667076 (u : Bool) : FourHoles := if u then ({0,1,4,5},{2},{0},{1,7}) else ({0,1,4,5},{0},{6},{0,6})
def gLater2050515455667677 (u : Bool) : FourHoles := if u then ({0,1,4,5},{2},{0},{0,1}) else ({0,1,4,5},{0},{6},{6,7})
def gLater205051546071 (u : Bool) : FourHoles := if u then ({1,4,5},{2},{6},{6}) else ({0,1,4},{0},{0},{1})
def gLater2050525455606677 (u : Bool) : FourHoles := if u then ({0,1,3,5},{2},{0,6},{0}) else ({0,2,4,5},{0},{0,6},{7})
def gLater205052545566707177 (u : Bool) : FourHoles := if u then ({0,1,3,5},{2},{0},{0,6,7}) else ({0,2,4,5},{0},{6},{0,1,7})
def gLater20505254557677 (u : Bool) : FourHoles := if u then ({0,1,3,5},{2},∅,{0,1}) else ({0,2,4,5},{0},∅,{6,7})
def gLater2050525461 (u : Bool) : FourHoles := if u then ({1,3,5},{2},{5},∅) else ({0,2,4},{0},{1},∅)
def gLater205052607071 (u : Bool) : FourHoles := if u then ({3,5},{2},{6},{6,7}) else ({0,2},{0},{0},{0,1})
def gLater2050535470 (u : Bool) : FourHoles := if u then ({1,2,5},{2},∅,{7}) else ({0,3,4},{0},∅,{0})
def gLater2051525455 (u : Bool) : FourHoles := if u then ({0,1,3,4},{2},∅,∅) else ({1,2,4,5},{0},∅,∅)
def gLater20515261 (u : Bool) : FourHoles := if u then ({3,4},{2},{5},∅) else ({1,2},{0},{1},∅)
def gLater2051527176 (u : Bool) : FourHoles := if u then ({3,4},{2},∅,{1,6}) else ({1,2},{0},∅,{1,6})
def gLater205172 (u : Bool) : FourHoles := if u then ({4},{2},∅,{5}) else ({1},{0},∅,{2})
def gLater205253 (u : Bool) : FourHoles := if u then ({2,3},{2},∅,∅) else ({2,3},{0},∅,∅)
def gLater205254556676 (u : Bool) : FourHoles := if u then ({0,1,3},{2},{0},{1}) else ({2,4,5},{0},{6},{6})
def gLater20535460 (u : Bool) : FourHoles := if u then ({1,2},{2},{6},∅) else ({3,4},{0},{0},∅)
def gLater20535471 (u : Bool) : FourHoles := if u then ({1,2},{2},∅,{6}) else ({3,4},{0},∅,{1})
def gLater215051525460667077 (u : Bool) : FourHoles := if u then ({1,3,4,5},{1},{0,6},{0,7}) else ({0,1,2,4},{1},{0,6},{0,7})
def gLater215051525560667077 (u : Bool) : FourHoles := if u then ({0,3,4,5},{1},{0,6},{0,7}) else ({0,1,2,5},{1},{0,6},{0,7})
def gLater215051535460667077 (u : Bool) : FourHoles := if u then ({1,2,4,5},{1},{0,6},{0,7}) else ({0,1,3,4},{1},{0,6},{0,7})
def gLater215051535560667077 (u : Bool) : FourHoles := if u then ({0,2,4,5},{1},{0,6},{0,7}) else ({0,1,3,5},{1},{0,6},{0,7})
def gLater215051545560667077 (u : Bool) : FourHoles := if u then ({0,1,4,5},{1},{0,6},{0,7}) else ({0,1,4,5},{1},{0,6},{0,7})
def gLater2150525360667077 (u : Bool) : FourHoles := if u then ({2,3,5},{1},{0,6},{0,7}) else ({0,2,3},{1},{0,6},{0,7})
def gLater21515253 (u : Bool) : FourHoles := if u then ({2,3,4},{1},∅,∅) else ({1,2,3},{1},∅,∅)
def gLater21515276 (u : Bool) : FourHoles := if u then ({3,4},{1},∅,{1}) else ({1,2},{1},∅,{6})
def gLater21515376 (u : Bool) : FourHoles := if u then ({2,4},{1},∅,{1}) else ({1,3},{1},∅,{6})
def gLater215171 (u : Bool) : FourHoles := if u then ({4},{1},∅,{6}) else ({1},{1},∅,{1})
def gLater21525371 (u : Bool) : FourHoles := if u then ({2,3},{1},∅,{6}) else ({2,3},{1},∅,{1})
def gLater2161 (u : Bool) : FourHoles := if u then (∅,{1},{5},∅) else (∅,{1},{1},∅)
def gLater2172 (u : Bool) : FourHoles := if u then (∅,{1},∅,{5}) else (∅,{1},∅,{2})
def gLater50515253 (u : Bool) : FourHoles := if u then ({2,3,4,5},∅,∅,∅) else ({0,1,2,3},∅,∅,∅)
def gLater5051525471 (u : Bool) : FourHoles := if u then ({1,3,4,5},∅,∅,{6}) else ({0,1,2,4},∅,∅,{1})
def gLater505152556066707677 (u : Bool) : FourHoles := if u then ({0,3,4,5},∅,{0,6},{0,1,7}) else ({0,1,2,5},∅,{0,6},{0,6,7})
def gLater505152556571 (u : Bool) : FourHoles := if u then ({0,3,4,5},∅,{1},{6}) else ({0,1,2,5},∅,{5},{1})
def gLater5051535476 (u : Bool) : FourHoles := if u then ({1,2,4,5},∅,∅,{1}) else ({0,1,3,4},∅,∅,{6})
def gLater505153556066707677 (u : Bool) : FourHoles := if u then ({0,2,4,5},∅,{0,6},{0,1,7}) else ({0,1,3,5},∅,{0,6},{0,6,7})
def gLater50515361 (u : Bool) : FourHoles := if u then ({2,4,5},∅,{5},∅) else ({0,1,3},∅,{1},∅)
def gLater5051536571 (u : Bool) : FourHoles := if u then ({2,4,5},∅,{1},{6}) else ({0,1,3},∅,{5},{1})
def gLater505154556066707176 (u : Bool) : FourHoles := if u then ({0,1,4,5},∅,{0,6},{1,6,7}) else ({0,1,4,5},∅,{0,6},{0,1,6})
def gLater50515461 (u : Bool) : FourHoles := if u then ({1,4,5},∅,{5},∅) else ({0,1,4},∅,{1},∅)
def gLater5051556066707177 (u : Bool) : FourHoles := if u then ({0,4,5},∅,{0,6},{0,6,7}) else ({0,1,5},∅,{0,6},{0,1,7})
def gLater5051607072 (u : Bool) : FourHoles := if u then ({4,5},∅,{6},{5,7}) else ({0,1},∅,{0},{0,2})
def gLater50525354 (u : Bool) : FourHoles := if u then ({1,2,3,5},∅,∅,∅) else ({0,2,3,4},∅,∅,∅)
def gLater5052556066717677 (u : Bool) : FourHoles := if u then ({0,3,5},∅,{0,6},{0,1,6}) else ({0,2,5},∅,{0,6},{1,6,7})
def gLater50526066707176 (u : Bool) : FourHoles := if u then ({3,5},∅,{0,6},{1,6,7}) else ({0,2},∅,{0,6},{0,1,6})
def gLater50535472 (u : Bool) : FourHoles := if u then ({1,2,5},∅,∅,{5}) else ({0,3,4},∅,∅,{2})
def gLater515254667677 (u : Bool) : FourHoles := if u then ({1,3,4},∅,{0},{0,1}) else ({1,2,4},∅,{6},{6,7})
def gLater51526176 (u : Bool) : FourHoles := if u then ({3,4},∅,{5},{1}) else ({1,2},∅,{1},{6})
def gLater51536166 (u : Bool) : FourHoles := if u then ({2,4},∅,{0,5},∅) else ({1,3},∅,{1,6},∅)
def gLater515372 (u : Bool) : FourHoles := if u then ({2,4},∅,∅,{5}) else ({1,3},∅,∅,{2})
def gLater517276 (u : Bool) : FourHoles := if u then ({4},∅,∅,{1,5}) else ({1},∅,∅,{2,6})
def gLater52536066707177 (u : Bool) : FourHoles := if u then ({2,3},∅,{0,6},{0,6,7}) else ({2,3},∅,{0,6},{0,1,7})
def gLater52536176 (u : Bool) : FourHoles := if u then ({2,3},∅,{5},{1}) else ({2,3},∅,{1},{6})
def gLater5272 (u : Bool) : FourHoles := if u then ({3},∅,∅,{5}) else ({2},∅,∅,{2})
def gLater606171 (u : Bool) : FourHoles := if u then (∅,∅,{5,6},{6}) else (∅,∅,{0,1},{1})
def gLater60657076 (u : Bool) : FourHoles := if u then (∅,∅,{1,6},{1,7}) else (∅,∅,{0,5},{0,6})
def gLater7172 (u : Bool) : FourHoles := if u then (∅,∅,∅,{5,6}) else (∅,∅,∅,{1,2})

def need2256 : List (Bool → FourHoles) :=
  [gLater2050515255667177,
   gLater20505152606670,
   gLater20505152606676,
   gLater2050515265,
   gLater20505153,
   gLater2050515455606670,
   gLater2050515455667677,
   gLater205051546071,
   gLater2050525455606677,
   gLater2050525461,
   gLater205052607071,
   gLater2050535470,
   gLater2051525455,
   gLater20515261,
   gLater205253,
   gLater205254556676,
   gLater20535460,
   gLater20535471,
   gLater215051525460667077,
   gLater215051525560667077,
   gLater215051535460667077,
   gLater215051535560667077,
   gLater215051545560667077,
   gLater2150525360667077,
   gLater21515253,
   gLater21515276,
   gLater21515376,
   gLater215171,
   gLater21525371,
   gLater2161,
   gLater505152556571,
   gLater50515361,
   gLater50515461,
   gLater51536166]

def need2265 : List (Bool → FourHoles) :=
  [gLater205051525566707677,
   gLater2050515255667177,
   gLater20505152607076,
   gLater2050515265,
   gLater20505153,
   gLater20505154556076,
   gLater205051545566707177,
   gLater2050515455667076,
   gLater2050515455667677,
   gLater205051546071,
   gLater205052545566707177,
   gLater20505254557677,
   gLater205052607071,
   gLater2050535470,
   gLater2051525455,
   gLater20515261,
   gLater2051527176,
   gLater205172,
   gLater205253,
   gLater205254556676,
   gLater20535471,
   gLater21515276,
   gLater21515376,
   gLater215171,
   gLater21525371,
   gLater2172,
   gLater5051525471,
   gLater50515361,
   gLater50515461,
   gLater50535472,
   gLater515254667677,
   gLater5272]

def need3255 : List (Bool → FourHoles) :=
  [gLater50515253,
   gLater5051525471,
   gLater505152556066707677,
   gLater505152556571,
   gLater5051535476,
   gLater505153556066707677,
   gLater50515361,
   gLater5051536571,
   gLater505154556066707176,
   gLater50515461,
   gLater5051556066707177,
   gLater5051607072,
   gLater50525354,
   gLater5052556066717677,
   gLater50526066707176,
   gLater50535472,
   gLater515254667677,
   gLater51526176,
   gLater515372,
   gLater517276,
   gLater52536066707177,
   gLater52536176,
   gLater5272,
   gLater606171,
   gLater60657076,
   gLater7172]

private def fallback27 : List (Bool → FourHoles) :=
  (fun u => (∅,∅,g717276 u)) :: narrowCore.map (fun f u => (∅,f u))

abbrev TableList27 := List (Bool → FourHoles)

private def oriented27 (ls : TableList27) : List FourHoles :=
  (fallback27 ++ ls).flatMap (fun f => [f false,f true])

private def selected67 (ls : TableList27) (b c : Finset ℕ) : List FourHoles :=
  (oriented27 ls).filter fun g => decide (b ⊆ omitFour g 6 ∧ c ⊆ omitFour g 7)

private def selected2 (v : List FourHoles) (a : Finset ℕ) : List FourHoles :=
  v.filter fun g => decide (a ⊆ omitFour g 2)

private def Cover27 (ls : TableList27) (x y z : ℕ) : Prop :=
  ∀ b ∈ powersetCard y (range 7), 2 ∈ b → 3 ∈ b → 4 ∈ b →
  ∀ c ∈ powersetCard z (range 8), 3 ∈ c → 4 ∈ c → (2 ∈ c ∨ 5 ∈ c) →
  ∀ a ∈ powersetCard x (range 3), ∀ d ∈ powersetCard 2 (range 6),
    (selected2 (selected67 ls b c) a).any (fun g => decide (d ⊆ omitFour g 5)) = true

private instance (ls : TableList27) (x y z : ℕ) : Decidable (Cover27 ls x y z) := by
  unfold Cover27
  infer_instance

private theorem cover2256 : Cover27 need2256 2 5 6 := by decide +kernel
private theorem cover2265 : Cover27 need2265 2 6 5 := by decide +kernel
private theorem cover3255 : Cover27 need3255 3 5 5 := by decide +kernel

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad hr

private theorem coveredOld27 : ∀ g ∈ narrowCore, blockedThree 2 n j g := by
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

variable (ls : TableList27) (hn : ∀ g ∈ ls, blockedFour n j g)
include hn

private theorem reject_selected27 (g : FourHoles) (hg : g ∈ oriented27 ls) :
    ¬fitsFour g (strongMarks n j 2) (strongMarks n j 5)
      (strongMarks n j 6) (strongMarks n j 7) := by
  obtain ⟨f,hf,hg'⟩ := List.mem_flatMap.mp hg
  have hc : blockedFour n j f := by
    rcases List.mem_append.mp hf with hh|hh
    · rcases List.mem_cons.mp hh with rfl|hh
      · intro u hu
        exact closed717276 hij hj hbad hr u ⟨hu.2.2.1,hu.2.2.2⟩
      obtain ⟨f',hf',rfl⟩ := List.mem_map.mp hh
      intro u hu
      exact coveredOld27 hij hj hbad hr f' hf' u ⟨hu.1,hu.2.2.1,hu.2.2.2⟩
    exact hn f hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg'
  rcases hg' with rfl|rfl
  · exact hc false
  exact hc true

private theorem reject_shape27 {x y z : ℕ}
    (hc : Cover27 ls x y z) (hx : x ≤ 3) (hy : y ≤ 7) (hz : z ≤ 8)
    (h2 : (strongMarks n j 2).card ≤ x) (h5 : (strongMarks n j 5).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ y) (h7 : (strongMarks n j 7).card ≤ z) : False := by
  obtain ⟨a,ha,ha',ha''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 2 < 8)) h2 (by simpa using hx)
  obtain ⟨d,hd,hd',hd''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 5 < 8)) h5 (by decide)
  obtain ⟨b,hb,hb',hb''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 6 < 8)) h6 (by simpa using hy)
  obtain ⟨c,hc0,hc',hc''⟩ := exists_subsuperset_card_eq
    (strong_sub_grid hij hj hbad (by decide : 7 < 8)) h7 (by simpa using hz)
  have h64 := required_six hij hj hbad hr
  have h74 := CentralSeven.both hij hj hbad hr
  have hf := (OuterSeven.flank hij hj hbad hr).imp (fun h => hc0 h) (fun h => hc0 h)
  have h := hc b (mem_powersetCard.mpr ⟨hb',hb''⟩)
    (hb h64.1) (hb (CentralSix.central hij hj hbad hr)) (hb h64.2)
    c (mem_powersetCard.mpr ⟨hc',hc''⟩) (hc0 h74.1) (hc0 h74.2) hf
    a (mem_powersetCard.mpr ⟨ha',ha''⟩) d (mem_powersetCard.mpr ⟨hd',hd''⟩)
  obtain ⟨g,hg,hg5⟩ := List.any_eq_true.mp h
  obtain ⟨hg,hg2⟩ := List.mem_filter.mp hg
  obtain ⟨hg,hg67⟩ := List.mem_filter.mp hg
  obtain ⟨hg6,hg7⟩ := of_decide_eq_true hg67
  exact reject_selected27 hij hj hbad hr ls hn g hg
    ⟨ha.trans (of_decide_eq_true hg2),hd.trans (of_decide_eq_true hg5),
      hb.trans hg6,hc0.trans hg7⟩

omit hn

theorem reject2256 (h : ∀ f ∈ need2256, blockedFour n j f)
    (h2 : (strongMarks n j 2).card ≤ 2) (h5 : (strongMarks n j 5).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ 5) (h7 : (strongMarks n j 7).card ≤ 6) : False :=
  reject_shape27 hij hj hbad hr need2256 h cover2256
    (by decide) (by decide) (by decide) h2 h5 h6 h7

theorem reject2265 (h : ∀ f ∈ need2265, blockedFour n j f)
    (h2 : (strongMarks n j 2).card ≤ 2) (h5 : (strongMarks n j 5).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ 6) (h7 : (strongMarks n j 7).card ≤ 5) : False :=
  reject_shape27 hij hj hbad hr need2265 h cover2265
    (by decide) (by decide) (by decide) h2 h5 h6 h7

theorem reject3255 (h : ∀ f ∈ need3255, blockedFour n j f)
    (h2 : (strongMarks n j 2).card ≤ 3) (h5 : (strongMarks n j 5).card ≤ 2)
    (h6 : (strongMarks n j 6).card ≤ 5) (h7 : (strongMarks n j 7).card ≤ 5) : False :=
  reject_shape27 hij hj hbad hr need3255 h cover3255
    (by decide) (by decide) (by decide) h2 h5 h6 h7

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Gaps
