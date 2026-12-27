module

public import Erdos699.EightBinomialAP
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEvenMask14_20_7
public import Erdos699.EightEvenMask3_4_2
public import Erdos699.EightEvenMask8_11_4
public import Erdos699.EightEvenMask8_12_3
public import Erdos699.EightReverseSevenMid

/-!
# Four binomial comparisons at the middle position 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.BinomialCuts
open Slots Nine Nine.Combine Fourteen ProductBound AP AP.Interval Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem factor8_12_3 : Trim.Bound 56 84 21 3550720910661493 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,7101441821322986,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (84*r) (21*r))
    (S:=322) (r:=r) (L:=7101441821322986) Sharp.sharp EvenCarry8_12_3.upper hr ?_
  intro q hq
  have h := EvenCarry8_12_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+84+21))] at h
  exact h

private def input0 : CostRow :=
  ⟨7,3,2,154,140,280,845301,433851,547459,
   9180022214785086190754334800203263465642872999970287592092265115522289210895479562835918492115574194013055926273702639258552775657966114394878601112584192,
   173407470181718769912735967859351140143316203722324090072561646965984983103580344901969291433746663451918751451324081988075397252053129563260483273290398209243707429818306611120688340050800748893463730776624149677326377098458649553013496785713612321414710964323305942761027563098,
   195521,4932,1807193⟩

private theorem numeric0 : input0.valid := by decide +kernel

def cut0 : Row := ⟨⟨1,1,0,1⟩, ⟨547459,433851,0,845301⟩, 1807193⟩

theorem valid0 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut0.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Binomial.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input0) (Y:=49) (W:=4)
    (i:=1) (j:=0) (l:=2) factor8_12_3 (by decide +kernel) numeric0 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 845301 + min (low 8 1000000 n 3) 433851 +
    min (low 8 1000000 n 2) 547459 < 1807193 at h
  simp only [cut0, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor14_20_7 : Trim.Bound 56 80 28 646171647340317440 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1292343294680634880,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (80*r) (28*r))
    (S:=328) (r:=r) (L:=1292343294680634880) Sharp.sharp EvenCarry14_20_7.upper hr ?_
  intro q hq
  have h := EvenCarry14_20_7.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+80+28))] at h
  exact h

private def input1 : CostRow :=
  ⟨7,3,2,168,136,272,873329,399143,503663,
   3709046933671971131493892189309645339053221788301318563800501538543697857169101645117861213822734048773462378477139670481266351474456101747364905056297651259047936,
   1367700126750050777522866569151477707608512554525357428185255554880061929313455054379158426762284739512749246542294793055312639702918008372596104214710520760354966889102422857983390384280570410221317077796084996064991091590930123147257615439986523111522461473104066153881199629430692893,
   185170,5332,1753946⟩

private theorem numeric1 : input1.valid := by decide +kernel

def cut1 : Row := ⟨⟨1,1,0,1⟩, ⟨503663,399143,0,873329⟩, 1753946⟩

theorem valid1 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut1.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Binomial.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input1) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) factor14_20_7 (by decide +kernel) numeric1 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 873329 + min (low 8 1000000 n 3) 399143 +
    min (low 8 1000000 n 2) 503663 < 1753946 at h
  simp only [cut1, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor8_11_4 : Trim.Bound 56 77 28 285229369720571680 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,570458739441143360,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (77*r) (28*r))
    (S:=322) (r:=r) (L:=570458739441143360) Sharp.sharp EvenCarry8_11_4.upper hr ?_
  intro q hq
  have h := EvenCarry8_11_4.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+77+28))] at h
  exact h

private def input2 : CostRow :=
  ⟨7,3,2,168,133,266,900326,402405,507779,
   49486873246740186162898579809200591422591240198209648722969517738673264932605422289671126076362432567766064792996586825827716109873894132548378698150966198272,
   11636875293105491016903781864270127616741987078580537718476361919258272076443005689440645940462986933895015138594666175822724014232329941724971023261356132078001791666348900812902802500544131828549308620038745042088350571888971385831167271340574481833557015899682154728190828586567,
   190894,5084,1776013⟩

private theorem numeric2 : input2.valid := by decide +kernel

def cut2 : Row := ⟨⟨1,1,0,1⟩, ⟨507779,402405,0,900326⟩, 1776013⟩

theorem valid2 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut2.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Binomial.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input2) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) factor8_11_4 (by decide +kernel) numeric2 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 900326 + min (low 8 1000000 n 3) 402405 +
    min (low 8 1000000 n 2) 507779 < 1776013 at h
  simp only [cut2, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor3_4_2 : Trim.Bound 60 80 40 12177337100063881216 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,24354674200127762432,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (80*r) (40*r))
    (S:=360) (r:=r) (L:=24354674200127762432) Sharp.sharp EvenCarry3_4_2.upper hr ?_
  intro q hq
  have h := EvenCarry3_4_2.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+80+40))] at h
  exact h

private def input3 : CostRow :=
  ⟨7,3,2,200,140,280,912797,360739,455203,
   146748710733348932239596998666414894903059734831897210474214202114218773807765622748241984900944947007077021861130029306506295303997595814572410323689547695159907528560276100870565789696,
   178243268520347781091863415759553697987380045304733272961171663711240183445559874434812712031525478162658506594348634189874327556785567525142768488352965068574052294933689755211843591588547140036016618026041058092383915584803217014297244896951550548406254409399299048576909034436856036808659605555082923476671466612239,
   162572,6729,1713339⟩

private theorem numeric3 : input3.valid := by decide +kernel

def cut3 : Row := ⟨⟨1,1,0,1⟩, ⟨455203,360739,0,912797⟩, 1713339⟩

theorem valid3 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut3.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Binomial.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input3) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) factor3_4_2 (by decide +kernel) numeric3 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 912797 + min (low 8 1000000 n 3) 360739 +
    min (low 8 1000000 n 2) 455203 < 1713339 at h
  simp only [cut3, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

end Erdos699.Peaks.Eight.BinomialCuts
