module

public import Erdos699.EightBridge7_7_16
public import Erdos699.EightBridge8_11_16
public import Erdos699.EightCuts237SixthB
public import Erdos699.EightCuts237Third
public import Erdos699.EightJointSlots

/-!
# Capped inequalities for position pattern 7120
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Joint7120.Part2
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def r30 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,35,35,80,1000,211310,72011,
   43877319780634223292264689814340316953317310190541493662512972626983745502545049011818860205381,
   1363838059234333465952313010688613027289134127603494845208375254067023729794573228680725635622344870187294187717405000515315605370819867461174629102985237213140570329106923478168607908325488886551637881728954929687342051209362952136138991704123906261330791917084251865775120554142246904,
   306141141817034169290522914618967259350063225986470520107626000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   15404728801782,157207,14258801,
   942060470408030825313278470094888585381996996027759321723491797980791144801930828650449766065836511509186800874022529686630478647551489867943210413297408807374476998451693098178451329813776067146178700439118268078781659131086828408643896495925569057314145838770034030210534532322,
   6367,1456901⟩,
   ⟨5,2,839555⟩, ⟨7,2,617871⟩⟩

private theorem numeric30 : r30.numeric 1000000 100000000 := by decide +kernel

private theorem common30 : r30.seed.common :=
  by
    intro k s hk hs
    exact (BridgeFactor.f7_7_16 ((show 153298 ≤ r30.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut30 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,839555,617871⟩, 1456901⟩

theorem bound30 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut30.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 839555 + min (low 9 1000000 n 7) 617871 < 1456901 :=
    Twins.estimate hn.large hn.hn14 r30 numeric30 common30
  clear hn
  simp only [cut30, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

private def r31 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,32,44,64,1000,216164,84582,
   767202410775318062942289740779804679981725080034765365472250953068646960389041208361687,
   113973038862902741309161277433802347673817112650312033067070258375898176871970681585150770727091943896890222651689308501606537230984695523197864537355284314922940330005887149839488590373425388162909408035940692233000783865174558604923884324158868410959841005604429033900,
   148556674424509605619596297100133940120379362383908530749095000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   16490886832684,165245,5300319,
   21508115674467525133256619883947501056850349946417266642570758476989781181094949190793988059963938019579576248146573819424830845086871186432363787915406600998921008339309388736791125213406966637291076254089612342200535477204296571583710338943750366723210433183362,
   5719,1440038⟩,
   ⟨5,2,736679⟩, ⟨7,2,705130⟩⟩

private theorem numeric31 : r31.numeric 1000000 100000000 := by decide +kernel

private theorem common31 : r31.seed.common :=
  by
    intro k s hk hs
    exact (BridgeFactor.f8_11_16 ((show 160415 ≤ r31.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut31 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,736679,705130⟩, 1440038⟩

theorem bound31 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut31.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 736679 + min (low 9 1000000 n 7) 705130 < 1440038 :=
    Twins.estimate hn.large hn.hn14 r31 numeric31 common31
  clear hn
  simp only [cut31, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut32 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,590081,817544⟩, 1407625⟩

theorem bound32 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut32.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 590081 + min (low 9 1000000 n 7) 817544 < 1407625 :=
    pair_cap (u:=590080) (v:=817543) (p:=5) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut32, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut33 : Row := ⟨⟨0,1,1,0⟩, ⟨0,838081,546313,0⟩, 1384394⟩

theorem bound33 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut33.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 838081 + min (low 9 1000000 n 5) 546313 < 1384394 :=
    pair_cap (u:=838080) (v:=546312) (p:=3) (q:=5) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut33, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut34 : Row := ⟨⟨1,0,0,1⟩, ⟨734081,0,0,696630⟩, 1430711⟩

theorem bound34 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut34.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 734081 + min (low 9 1000000 n 7) 696630 < 1430711 :=
    pair_cap (u:=734080) (v:=696629) (p:=2) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut34, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut35 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,625113,755099⟩, 1380212⟩

theorem bound35 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut35.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 625113 + min (low 9 1000000 n 7) 755099 < 1380212 :=
    pair_cap (u:=625112) (v:=755098) (p:=5) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut35, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut36 : Row := ⟨⟨0,1,1,0⟩, ⟨0,805113,617677,0⟩, 1422790⟩

theorem bound36 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut36.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 805113 + min (low 9 1000000 n 5) 617677 < 1422790 :=
    pair_cap (u:=805112) (v:=617676) (p:=3) (q:=5) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut36, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut37 : Row := ⟨⟨1,0,1,0⟩, ⟨647613,0,880895,0⟩, 1528508⟩

theorem bound37 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut37.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 647613 + min (low 9 1000000 n 5) 880895 < 1528508 :=
    pair_cap (u:=647612) (v:=880894) (p:=2) (q:=5) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut37, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut38 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,540106,869421⟩, 1409527⟩

theorem bound38 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut38.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 540106 + min (low 9 1000000 n 7) 869421 < 1409527 :=
    pair_cap (u:=540105) (v:=869420) (p:=5) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut38, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut39 : Row := ⟨⟨1,1,0,0⟩, ⟨828106,700278,0,0⟩, 1528384⟩

theorem bound39 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut39.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 828106 + min (low 9 1000000 n 3) 700278 < 1528384 :=
    pair_cap (u:=828105) (v:=700277) (p:=2) (q:=3) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut39, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut40 : Row := ⟨⟨0,1,0,1⟩, ⟨0,886000,0,906061⟩, 1792061⟩

theorem bound40 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut40.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 886000 + min (low 9 1000000 n 7) 906061 < 1792061 :=
    pair_cap (u:=885999) (v:=906060) (p:=3) (q:=7) hn.large hn.hn14
      (by decide) (by decide) (by decide +kernel)
  clear hn
  simp only [cut40, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

def cut41 : Row := ⟨⟨1,1,0,1⟩, ⟨601414,762576,0,873987⟩, 2220769⟩

theorem bound41 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut41.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 601414 + min (low 9 1000000 n 3) 762576 + min (low 9 1000000 n 7) 873987 < 2220769 :=
    Erdos699.Peaks.Eight.Grid.StrongerSixthB.cut31 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut41, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut42 : Row := ⟨⟨1,1,0,1⟩, ⟨607813,770690,0,845050⟩, 2222138⟩

theorem bound42 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut42.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 607813 + min (low 9 1000000 n 3) 770690 + min (low 9 1000000 n 7) 845050 < 2222138 :=
    Erdos699.Peaks.Eight.Grid.StrongerSixthB.cut39 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut42, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut43 : Row := ⟨⟨1,1,0,1⟩, ⟨584497,870017,0,913192⟩, 2317782⟩

theorem bound43 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut43.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 584497 + min (low 9 1000000 n 3) 870017 + min (low 9 1000000 n 7) 913192 < 2317782 :=
    Erdos699.Peaks.Eight.Grid.StrongerThird.cut0 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut43, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut44 : Row := ⟨⟨1,1,0,1⟩, ⟨567374,899269,0,902601⟩, 2319399⟩

theorem bound44 {n : ℕ} (hn : JointSlots.Input n ⟨7,1,2,0⟩) : cut44.holds (levels n) := by
  have h : min (low 9 1000000 n 2) 567374 + min (low 9 1000000 n 3) 899269 + min (low 9 1000000 n 7) 902601 < 2319399 :=
    Erdos699.Peaks.Eight.Grid.StrongerThird.cut15 hn.large ((show 9 ≤ 14 by decide).trans hn.hn14)
  clear hn
  simp only [cut44, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Joint7120.Part2
