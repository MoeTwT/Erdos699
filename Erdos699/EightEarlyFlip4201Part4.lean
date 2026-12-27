module

public import Erdos699.EightCrestPeak14_31_21
public import Erdos699.EightEarlyFlip4201EstimatesPart0
public import Erdos699.EightEarlyFlip4201EstimatesPart1
public import Erdos699.EightEarlyFlipTransfer
public import Erdos699.EightJointSlots
public import Erdos699.FourteenGcd8_15_21
public import Erdos699.NineGcd2_4_9
public import Erdos699.NineGcd7_15_30

/-!
# Capped inequalities for position pattern 4201
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Flip4201.Part4
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut52 : Row := ⟨⟨1,1,1,0⟩, ⟨466870,675626,542019,0⟩, 1682089⟩

theorem bound52 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut52.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 675626 + min (low 9 1000000 n 5) 542019 + min (low 9 1000000 n 2) 466870 < 1682089 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_2_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut52, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut53 : Row := ⟨⟨1,1,1,0⟩, ⟨562502,629326,653045,0⟩, 1807503⟩

theorem bound53 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut53.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 629326 + min (low 9 1000000 n 5) 653045 + min (low 9 1000000 n 2) 562502 < 1807503 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_3_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut53, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut54 : Row := ⟨⟨1,1,1,0⟩, ⟨498646,718486,578910,0⟩, 1755482⟩

theorem bound54 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut54.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 718486 + min (low 9 1000000 n 5) 578910 + min (low 9 1000000 n 2) 498646 < 1755482 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_6_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut54, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut55 : Row := ⟨⟨1,1,1,0⟩, ⟨462759,690311,537246,0⟩, 1689775⟩

theorem bound55 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut55.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 690311 + min (low 9 1000000 n 5) 537246 + min (low 9 1000000 n 2) 462759 < 1689775 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_8_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut55, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut56 : Row := ⟨⟨1,1,1,0⟩, ⟨510656,629511,592854,0⟩, 1721325⟩

theorem bound56 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut56.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 629511 + min (low 9 1000000 n 5) 592854 + min (low 9 1000000 n 2) 510656 < 1721325 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_9_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut56, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut57 : Row := ⟨⟨1,1,1,0⟩, ⟨488397,673123,567012,0⟩, 1713636⟩

theorem bound57 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut57.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 673123 + min (low 9 1000000 n 5) 567012 + min (low 9 1000000 n 2) 488397 < 1713636 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_10_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut57, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut58 : Row := ⟨⟨1,1,1,0⟩, ⟨566449,574996,657627,0⟩, 1794941⟩

theorem bound58 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut58.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 574996 + min (low 9 1000000 n 5) 657627 + min (low 9 1000000 n 2) 566449 < 1794941 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_12_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut58, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut59 : Row := ⟨⟨1,1,1,0⟩, ⟨435232,778266,505289,0⟩, 1686144⟩

theorem bound59 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut59.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 778266 + min (low 9 1000000 n 5) 505289 + min (low 9 1000000 n 2) 435232 < 1686144 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_25_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut59, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut60 : Row := ⟨⟨1,1,1,0⟩, ⟨469681,744427,545283,0⟩, 1735778⟩

theorem bound60 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut60.holds (levels n) := by
  have h : min (low 9 1000000 n 3) 744427 + min (low 9 1000000 n 5) 545283 + min (low 9 1000000 n 2) 469681 < 1735778 := by
    obtain ⟨e2,d2⟩ := AP.Flip.transfer (p:=2) (t:=4) hn.hn14 (by decide) (by decide) hn.h2
    obtain ⟨e3,d3⟩ := AP.Flip.transfer (p:=3) (t:=2) hn.hn14 (by decide) (by decide) hn.h3
    obtain ⟨e5,d5⟩ := AP.Flip.transfer (p:=5) (t:=0) hn.hn14 (by decide) (by decide) hn.h5
    rw [e2,e3,e5]
    exact Estimates.bplus9_51_bound (s3:=2) (s5:=0) (s2:=4)
      hn.large (by decide) (by decide) (by decide) d3 d5 d2 (by decide) (by decide)
  clear hn
  simp only [cut60, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r61 : Joint :=
  ⟨⟨81,80,1,24,63,45,1000,443212,194713,
   8528100949591533164431643199184153356675290233141505357073686502439925866,
   22967526226912933001849006137151323555096664244524992751183558985658612490489579740026010915047000648954164525013042524599267746885627822871457478833786480262872760817344279736845400347900086266094454030927197406615709449542130573615285391566368890458144425449232345349451403477905194,
   2693158342087178599721215142085385741200008311719563587623260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   26871352192625,286109,3082,
   7453210701027069779889480244549241874766181536470124124192342634652822842310188189487345879299156391953277092796885139519792342634652822842310188189487345879299156391953277092796885139519792342634652822842310188189487345879299156391953277092796885139519792342634652822842310188190,
   7029,2660011⟩,
   .square ⟨3,4,1251582⟩, .two ⟨2,4,995659⟩ ⟨5,1,577962⟩⟩

private theorem numeric61 : r61.numeric 1000000 100000000 := by decide +kernel

private theorem common61 : r61.seed.common :=
  common_from r61.seed Erdos699.Peaks.Fourteen.Factors.f8_21_15 (by decide +kernel)

def cut61 : Row := ⟨⟨1,1,1,0⟩, ⟨995659,625791,577962,0⟩, 2116816⟩

theorem bound61 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut61.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1251582 +
      (min (low 9 1000000 n 2) 995659 + min (low 9 1000000 n 5) 577962) < 2660011 :=
    hn.joint r61 numeric61 common61 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 625791 + min (low 9 1000000 n 2) 995659 + min (low 9 1000000 n 5) 577962 < 2116816 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut61, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r62 : Joint :=
  ⟨⟨81,80,1,14,28,63,1000,602311,117069,
   374052624358164712447630007208791711787896084,
   407753418661570401587250275276840195985985896035319883050473952001894656152857505602308705037272631638321259430088040296092353258218663006085931062037102141251303096404355705421276596591125660730258470307018289157427388068296,
   2497697470832088667221696411399156706789028988645122566726810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   67439970876607,333740,1418,
   658864805230954390547733502921797947318932626621614388096561040072019062156365863339382838854719532307503526093088857545839210155148095909732016925246826516220028208744710860366713681241184767277856135401974612129760225670,
   4838,2459231⟩,
   .square ⟨3,4,1629216⟩, .two ⟨2,4,560684⟩ ⟨5,1,325467⟩⟩

private theorem numeric62 : r62.numeric 1000000 100000000 := by decide +kernel

private theorem common62 : r62.seed.common :=
  common_from r62.seed Erdos699.Peaks.Fourteen.Factors.f2_4_9 (by decide +kernel)

def cut62 : Row := ⟨⟨1,1,1,0⟩, ⟨504684,814608,325467,0⟩, 1644691⟩

theorem bound62 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut62.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1629216 +
      (min (low 9 1000000 n 2) 560684 + min (low 9 1000000 n 5) 325467) < 2459231 :=
    hn.joint r62 numeric62 common62 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 814608 + min (low 9 1000000 n 2) 504684 + min (low 9 1000000 n 5) 325467 < 1644691 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut62, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r63 : Joint :=
  ⟨⟨81,80,1,21,45,90,1000,596765,121579,
   5869611926909620359602313511839557393147740232507963048689988214936,
   57757719040462414153777970258359340409462429583758320189614689321059697159757458162140274693685088792380064346986479240705736796250093043168798006440380950666575741051416293988781836097702476568429691343527995745798588721355619619206132840429368888625847918039094638161688123018289275345197280023539497231954047763094258199610500980458,
   2864274538304748272474773422335169318912531630322087440608300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   65594136898148,225105,755416,
   76471514419922244626616556117701327141739338597721547908728700477617630550584049053766401558876168892371885159964840564669003568894489923432916432799940694928357355417412392641935039766168574666144217226005273915299649464665826511485062535080008895760746396687388141103709744035074713800078367416099208912705052580300126023277241,
   10334,2459349⟩,
   .square ⟨3,4,1584118⟩, .two ⟨2,4,594278⟩ ⟨5,1,344967⟩⟩

private theorem numeric63 : r63.numeric 1000000 100000000 := by decide +kernel

private theorem common63 : r63.seed.common :=
  common_from r63.seed Erdos699.Peaks.Fourteen.Factors.f7_15_30 (by decide +kernel)

def cut63 : Row := ⟨⟨1,1,1,0⟩, ⟨594278,792059,344967,0⟩, 1699297⟩

theorem bound63 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut63.holds (levels n) := by
  have source : min (2 * low 9 1000000 n 3) 1584118 +
      (min (low 9 1000000 n 2) 594278 + min (low 9 1000000 n 5) 344967) < 2459349 :=
    hn.joint r63 numeric63 common63 (fun _ => Or.inr rfl)
  rw [Nat.add_comm] at source
  have h : min (low 9 1000000 n 3) 792059 + min (low 9 1000000 n 2) 594278 + min (low 9 1000000 n 5) 344967 < 1699297 :=
    JointSlots.reduce_square source (by decide) (by decide) (by decide)
  clear source
  clear hn
  simp only [cut63, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

private def r64 : Erdos699.Seven.JointPade.Pair :=
  ⟨⟨50,49,1,28,62,42,1000,233817,124211,
   124902409345464967882887519472749671290106923738597451717922570375778768017515,
   109535724763229673914983948663989471962730911006205483251606051676402692388094921940166919687052863925983567423490385058755039299964440970724312377873764954418935147758488058609525693900533667925811747552334331076660595837549589952285501776607207646561038,
   3459587832572304744734576416142993878553693221348050221691170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   20869986055755,169557,98082,
   4405608120047877579648644640427283539322978605549825614824735186442331228598038810036449154204062319650467457884770508228276734889998598621561550539344630003466487224975020900878856467037784710752227727819579535490711853347199282233233416936848759202,
   5319,1406145⟩,
   ⟨5,2,551179⟩, ⟨7,2,856812⟩⟩

private theorem numeric64 : r64.numeric 1000000 100000000 := by decide +kernel

private theorem common64 : r64.seed.common :=
  by
    intro k s hk hs
    exact (NewCrestPeak.f14_31_21 ((show 165297 ≤ r64.seed.t by decide +kernel).trans hk) hs _ _ _).toSlot

def cut64 : Row := ⟨⟨0,0,1,1⟩, ⟨0,0,551179,856812⟩, 1406145⟩

theorem bound64 {n : ℕ} (hn : JointSlots.Input n ⟨4,2,0,1⟩) : cut64.holds (levels n) := by
  have h : min (low 9 1000000 n 5) 551179 + min (low 9 1000000 n 7) 856812 < 1406145 :=
    Twins.estimate hn.large hn.hn14 r64 numeric64 common64
  clear hn
  simp only [cut64, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self]
  omega

end Erdos699.Peaks.Eight.Flip4201.Part4
