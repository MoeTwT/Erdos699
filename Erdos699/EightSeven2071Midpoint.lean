module

public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimBound
public import Erdos699.EightEvenMask10_17_1
public import Erdos699.EightEvenMask12_19_3
public import Erdos699.EightEvenMask12_21_1
public import Erdos699.EightEvenMask3_4_2
public import Erdos699.EightEvenMask5_8_1
public import Erdos699.EightEvenMask6_10_1
public import Erdos699.EightEvenMask9_15_1
public import Erdos699.EightReverseSevenMid

/-!
# Ten estimates from the identity 49 = 48 + 1
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Seven2071.Rows
open Slots Nine Nine.Combine Fourteen ProductBound AP AP.Interval Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem factor10_17_1 : Trim.Bound 60 102 6 3519769325 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,7039538651,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (102*r) (6*r))
    (S:=336) (r:=r) (L:=7039538651) Sharp.sharp EvenCarry10_17_1.upper hr ?_
  intro q hq
  have h := EvenCarry10_17_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+102+6))] at h
  exact h

private def input74 : CostRow :=
  ⟨7,3,2,132,162,324,766702,531238,670348,
   31403388473104611116160363767055988785154052809864238709325089023528343142116578819034831104616004208457346576166721468365590224026771345165516800,
   1017087630217024667991163638513942382125865926197978747568514998190861527913562402114725563899534869438242904811892291094132186511965918602661376815192882573165522485557563383742323326809081226888135615598338940144076305478923936292562497351763215618395925263941801367272173549901577879,
   206897,4770,1958865⟩

private theorem numeric74 : input74.valid := by decide +kernel

def col74 : Row := ⟨⟨1,1,0,1⟩, ⟨670348,531238,0,766702⟩, 1958865⟩

theorem valid74 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col74.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input74) (Y:=49) (W:=17)
    (i:=1) (j:=0) (l:=2) factor10_17_1 (by decide +kernel) numeric74 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 766702 + min (low 8 1000000 n 3) 531238 +
    min (low 8 1000000 n 2) 670348 < 1958865 at h
  simp only [col74, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private def input75 : CostRow :=
  ⟨7,3,2,132,162,324,762130,528070,666350,
   234400412000614863816106879227126335182243272775478311967033458855341718818520902312076283926928389031707633907890034022420585234942120346536378368,
   7591720866896938919976448129589227290388426295360278688923336954376883235171519467491045661398601379399506470410480491648805429122395315844676921577330771464120057247607791420655117514508205194048670837325754017816816534152192777498119356871633390835166932722007569959050257350376889413,
   205663,4813,1953146⟩

private theorem numeric75 : input75.valid := by decide +kernel

def col75 : Row := ⟨⟨1,1,0,1⟩, ⟨666350,528070,0,762130⟩, 1953146⟩

theorem valid75 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col75.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input75) (Y:=49) (W:=17)
    (i:=1) (j:=0) (l:=2) factor10_17_1 (by decide +kernel) numeric75 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 762130 + min (low 8 1000000 n 3) 528070 +
    min (low 8 1000000 n 2) 666350 < 1953146 at h
  simp only [col75, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor12_19_3 : Trim.Bound 60 95 15 64036920184838 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,128073840369677,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (95*r) (15*r))
    (S:=340) (r:=r) (L:=128073840369677) Sharp.sharp EvenCarry12_19_3.upper hr ?_
  intro q hq
  have h := EvenCarry12_19_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+95+15))] at h
  exact h

private def input76 : CostRow :=
  ⟨7,3,2,150,155,310,803259,468616,591328,
   65006550384012527976871458658344430354738527207802083744182870874024202224893342623771413237013454815835117670136722456616244485069483519533273239882039296000,
   260378586418374549488462930599116883188249489935075847531232733596254034021985957805829109761410990968356595991154259699846387771550801051639416824347798545272707367824311227989912234182255365926905506642407270085234091085725881617599497520380221262468450278940977120294734944507119147802559569,
   190751,5320,1859272⟩

private theorem numeric76 : input76.valid := by decide +kernel

def col76 : Row := ⟨⟨1,1,0,1⟩, ⟨591328,468616,0,803259⟩, 1859272⟩

theorem valid76 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col76.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input76) (Y:=49) (W:=6)
    (i:=1) (j:=0) (l:=2) factor12_19_3 (by decide +kernel) numeric76 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 803259 + min (low 8 1000000 n 3) 468616 +
    min (low 8 1000000 n 2) 591328 < 1859272 at h
  simp only [col76, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor12_21_1 : Trim.Bound 60 105 5 1107458150 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,2214916301,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (105*r) (5*r))
    (S:=340) (r:=r) (L:=2214916301) Sharp.sharp EvenCarry12_21_1.upper hr ?_
  intro q hq
  have h := EvenCarry12_21_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+105+5))] at h
  exact h

private def input77 : CostRow :=
  ⟨7,3,2,130,165,330,745868,534471,674428,
   1972488711277587102247496512319858224824196720374344329008555223751313142401292472188128962268572225371932563740672293919610391047048455286381608960,
   456841747225091460505781997250885127425472378568513694643100737805256124862653048736615143349297782062614265348451212683601579139976052421590555764360392088388754381555547324391452064514773409799903376616348375905028274133148886661516369473417752594486106997748957912058773432397374513896,
   204372,4872,1952960⟩

private theorem numeric77 : input77.valid := by decide +kernel

def col77 : Row := ⟨⟨1,1,0,1⟩, ⟨674428,534471,0,745868⟩, 1952960⟩

theorem valid77 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col77.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input77) (Y:=49) (W:=21)
    (i:=1) (j:=0) (l:=2) factor12_21_1 (by decide +kernel) numeric77 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 745868 + min (low 8 1000000 n 3) 534471 +
    min (low 8 1000000 n 2) 674428 < 1952960 at h
  simp only [col77, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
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

private def input78 : CostRow :=
  ⟨7,3,2,200,140,280,904938,357633,451283,
   5953120946404624263772016070836468067425942470666549303121273913034145099369407307302950348941139698992670643938301866848701021832956808761532685522357426250073644351598892349537044660224,
   7230753374883049051018307555289974372333099617790146718522197489227708266214534011824845462990103517304431941060417570969707904060718063045765292743088573393387960009795297206948397667195266157313410258575018791095849694303782056485278268596886002965232417102170631533170653187181661874803149789840648235336727154945389,
   161172,6821,1707197⟩

private theorem numeric78 : input78.valid := by decide +kernel

def col78 : Row := ⟨⟨1,1,0,1⟩, ⟨451283,357633,0,904938⟩, 1707197⟩

theorem valid78 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col78.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input78) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) factor3_4_2 (by decide +kernel) numeric78 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 904938 + min (low 8 1000000 n 3) 357633 +
    min (low 8 1000000 n 2) 451283 < 1707197 at h
  simp only [col78, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private def input79 : CostRow :=
  ⟨7,3,2,200,140,280,899540,355500,448592,
   78594684371025929420011765283930561979937877256093424730341038872754200764531877919755367143852844344340349360245749597654349423535422602611259244571709907068865161593450848572450808004608,
   95462327134660709213969990717622610957622446168649938726109276522625092416737714954355425072180824106941394724008599015994688091408148706843940356866533543593643300438036988096638432722922265940242769265339630562295310600806887131881919926393364230833677581633101377283962951986795569289472952735542627628699879295375094,
   160211,6885,1702979⟩

private theorem numeric79 : input79.valid := by decide +kernel

def col79 : Row := ⟨⟨1,1,0,1⟩, ⟨448592,355500,0,899540⟩, 1702979⟩

theorem valid79 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col79.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input79) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) factor3_4_2 (by decide +kernel) numeric79 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 899540 + min (low 8 1000000 n 3) 355500 +
    min (low 8 1000000 n 2) 448592 < 1702979 at h
  simp only [col79, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor5_8_1 : Trim.Bound 60 96 12 897805196190 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1795610392380,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (96*r) (12*r))
    (S:=336) (r:=r) (L:=1795610392380) Sharp.sharp EvenCarry5_8_1.upper hr ?_
  intro q hq
  have h := EvenCarry5_8_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+96+12))] at h
  exact h

private def input80 : CostRow :=
  ⟨7,3,2,144,156,312,801701,490338,618738,
   62357430201985385132060734611590189173812259440252920542089298433387742474574129201976867481248224652191978867948625068550973653622795153086882156380160,
   7917756793323870977092083498975849173851008198245833258591797729867032258050133323775458622130218775059334756892230283204351374192597450074595911543481048338886282938296051740620480083454832447575927084776486729449613272632817245547093919410067816667296995042708159471984702570738144560153,
   198313,5042,1903227⟩

private theorem numeric80 : input80.valid := by decide +kernel

def col80 : Row := ⟨⟨1,1,0,1⟩, ⟨618738,490338,0,801701⟩, 1903227⟩

theorem valid80 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col80.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input80) (Y:=49) (W:=8)
    (i:=1) (j:=0) (l:=2) factor5_8_1 (by decide +kernel) numeric80 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 801701 + min (low 8 1000000 n 3) 490338 +
    min (low 8 1000000 n 2) 618738 < 1903227 at h
  simp only [col80, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor6_10_1 : Trim.Bound 60 100 10 516934042162 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1033868084325,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (100*r) (10*r))
    (S:=340) (r:=r) (L:=1033868084325) Sharp.sharp EvenCarry6_10_1.upper hr ?_
  intro q hq
  have h := EvenCarry6_10_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+100+10))] at h
  exact h

private def input81 : CostRow :=
  ⟨7,3,2,140,160,320,773217,498902,629544,
   1034524905332311535994576002691991085141436355975187027087545335272472384587209970146673023910829382020563791497714530306621278428441054754833973171453952,
   513315523577849209474815729718131861826204315619744322520197490917634504485866871591447594581182456145475248141776814417009770089059383780919082144022545359394573641091319436151099614940085862599956301484601980590804944734101470841804900019189838790020752406438104269480254126860301065317114,
   196732,5113,1899895⟩

private theorem numeric81 : input81.valid := by decide +kernel

def col81 : Row := ⟨⟨1,1,0,1⟩, ⟨629544,498902,0,773217⟩, 1899895⟩

theorem valid81 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col81.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input81) (Y:=49) (W:=10)
    (i:=1) (j:=0) (l:=2) factor6_10_1 (by decide +kernel) numeric81 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 773217 + min (low 8 1000000 n 3) 498902 +
    min (low 8 1000000 n 2) 629544 < 1899895 at h
  simp only [col81, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor9_15_1 : Trim.Bound 63 105 7 20990171315 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,41980342630,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (63*r) (105*r) (7*r))
    (S:=350) (r:=r) (L:=41980342630) Sharp.sharp EvenCarry9_15_1.upper hr ?_
  intro q hq
  have h := EvenCarry9_15_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(63+105+7))] at h
  exact h

private def input82 : CostRow :=
  ⟨7,3,2,140,168,336,776510,526078,663836,
   232195883706577014749021336232999060867090346615903742822658272432555614622987573288555887379169082074595849934094988057724488902654541544435285693038592,
   20279238207922745185060149378411950803903282941851034691705758350950795952641072061152488392413421656959834165126072350520330194966041827736186164994817458049895182260830998987463725252900701609460090942224489004830657121412129707780857362776475090510879466148749108242358495446065597748869622749013,
   197570,5219,1957845⟩

private theorem numeric82 : input82.valid := by decide +kernel

def col82 : Row := ⟨⟨1,1,0,1⟩, ⟨663836,526078,0,776510⟩, 1957845⟩

theorem valid82 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col82.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input82) (Y:=49) (W:=15)
    (i:=1) (j:=0) (l:=2) factor9_15_1 (by decide +kernel) numeric82 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 776510 + min (low 8 1000000 n 3) 526078 +
    min (low 8 1000000 n 2) 663836 < 1957845 at h
  simp only [col82, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private def input83 : CostRow :=
  ⟨7,3,2,140,168,336,771906,522959,659901,
   1881902796028779768684131103091637327298329152175784701218332928751660608606808540764605231421200677218008665519926854577905579453924293132683484145385472,
   164359309371092359716116738998806407410414812025223155570172264715288495723832296817256643061890350678755910218509810375528250543893051482101298053850071013653799055975059532502207584757294961881203382880959345424102015513286494300990226269887975974092147904360364103054978937346728002509761031063994,
   196399,5265,1952166⟩

private theorem numeric83 : input83.valid := by decide +kernel

def col83 : Row := ⟨⟨1,1,0,1⟩, ⟨659901,522959,0,771906⟩, 1952166⟩

theorem valid83 {n : ℕ} (hn : JointSlots.Input n ⟨2,0,7,1⟩) :
    col83.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input83) (Y:=49) (W:=15)
    (i:=1) (j:=0) (l:=2) factor9_15_1 (by decide +kernel) numeric83 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 771906 + min (low 8 1000000 n 3) 522959 +
    min (low 8 1000000 n 2) 659901 < 1952166 at h
  simp only [col83, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

end Erdos699.Peaks.Eight.Seven2071.Rows
