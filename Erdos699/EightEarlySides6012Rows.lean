module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightCuts237FifthB
public import Erdos699.EightCuts237FifthC
public import Erdos699.EightCuts237FifthD
public import Erdos699.EightCuts237Fourth
public import Erdos699.EightCuts237SixthB
public import Erdos699.EightCuts237SixthC
public import Erdos699.EightCuts237SixthD
public import Erdos699.EightCuts237Third

/-!
# Three-prime estimates for the interpolation certificate
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides6012
open Slots Nine Fourteen Grid
set_option maxHeartbeats 14000000
set_option maxRecDepth 65000
set_option Elab.async false

def moreCuts : List Cut :=
  [⟨553934,887209,883948,2294216⟩,
    ⟨542856,869465,866269,2268332⟩,
    ⟨641024,812801,799816,2253103⟩,
    ⟨608603,824912,848392,2271136⟩,
    ⟨604795,819751,843084,2263183⟩,
    ⟨602909,817194,840455,2259244⟩,
    ⟨635737,806097,810370,2248914⟩,
    ⟨597888,758106,868864,2213613⟩,
    ⟨630371,799293,815125,2243829⟩,
    ⟨638084,809073,806099,2250896⟩,
    ⟨545453,852998,877936,2273551⟩,
    ⟨554322,843439,871462,2265042⟩,
    ⟨568719,841307,886999,2276198⟩,
    ⟨613332,777688,838463,2228575⟩,
    ⟨607813,770690,845050,2222138⟩,
    ⟨610262,773795,841038,2224552⟩,
    ⟨620461,786727,830161,2236201⟩,
    ⟨615603,780568,835976,2230818⟩,
    ⟨544958,863739,887338,2285243⟩,
    ⟨541270,857895,881334,2276548⟩,
    ⟨537633,886215,905598,2309672⟩]

def rows := Interleave.table .ordinary moreCuts

theorem rows_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n) := by
  apply Interleave.table_valid hn hn14
  intro r h
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthB.cut25 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthB.cut29 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthB.cut33 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthB.cut37 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthB.cut38 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthB.cut39 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthC.cut65 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthC.cut68 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthD.cut90 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFifthD.cut92 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFourth.cut4 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerFourth.cut11 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthB.cut24 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthB.cut37 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthB.cut39 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthB.cut47 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthC.cut50 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthC.cut70 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthD.cut72 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerSixthD.cut75 hn ((show 9 ≤ 14 by decide).trans hn14)
  rcases List.mem_cons.mp h with hr|h
  · subst r
    exact Erdos699.Peaks.Eight.Grid.StrongerThird.cut9 hn ((show 9 ≤ 14 by decide).trans hn14)
  cases h

end Erdos699.Peaks.Eight.Sides6012
