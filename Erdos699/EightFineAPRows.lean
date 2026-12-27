module

public import Erdos699.EightBinomialFine
public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightFineMask10_14_7HI
public import Erdos699.EightFineMask12_17_6HI
public import Erdos699.EightFineMask13_21_4HI
public import Erdos699.EightFineMask14_24_3HI
public import Erdos699.EightFineMask16_27_4HI
public import Erdos699.EightFineMask27_48_4TC
public import Erdos699.EightFineMask30_43_15LO
public import Erdos699.EightFineMask53_96_6TC
public import Erdos699.EightFineMask54_97_7TC
public import Erdos699.EightFineMask55_97_9HI
public import Erdos699.EightFineMask56_101_7HI
public import Erdos699.EightFineMask57_100_10TC
public import Erdos699.EightFineMask58_100_11TC
public import Erdos699.EightFineMask58_90_29
public import Erdos699.EightFineMask58_92_23TB
public import Erdos699.EightFineMask59_108_6
public import Erdos699.EightFineMask60_107_8TC
public import Erdos699.EightFineMask60_99_17HI
public import Erdos699.EightFineMask8_10_5LO
public import Erdos699.EightReverseSevenMid

/-!
# Estimates for the progression with middle position one
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FineRows
open Slots Nine Nine.Combine Fourteen ProductBound AP AP.Interval Erdos699.Seven.Analytic

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem factor10_14_7HI : Fine.Bound 50 70 35 103158501708115792 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,110562544565763376,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (50*r) (70*r) (35*r))
    (S:=310) (r:=r) (L:=110562544565763376) Sharp.sharp FineCarry10_14_7HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry10_14_7HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(50+70+35))] at h
  exact h

private def input56 : CostRow :=
  ⟨7,3,2,170,120,240,879270,350409,442168,
   24719709521347304885470045396752891579458616434253190774845822619461277881306054675087191562780633471414833964644802739985846397700672822280180256895113167984656384,
   1175906763218846643976285810470771849097346445302865384841058994154422697008731612114877111305980244320672085334769717878143376128550774098277620940142419136537253601026906586409924614231938333962280807667979341463217809130187531883386727708446508619909062730953311326029682,
   184236,5141,1671258⟩

private theorem numeric56 : input56.valid := by decide +kernel

def cut56 : Row := ⟨⟨1,1,0,1⟩, ⟨442168,350409,0,879270⟩, 1671258⟩

theorem bound56 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut56.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input56) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) factor10_14_7HI (by decide +kernel) numeric56 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 879270 + min (low 8 1000000 n 3) 350409 +
    min (low 8 1000000 n 2) 442168 < 1671258 at h
  simp only [cut56, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor12_17_6HI : Fine.Bound 60 85 30 263788814619473165141 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,282721851223057104896,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (85*r) (30*r))
    (S:=350) (r:=r) (L:=282721851223057104896) Sharp.sharp FineCarry12_17_6HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry12_17_6HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+85+30))] at h
  exact h

private def input57 : CostRow :=
  ⟨7,3,2,180,145,290,878492,399535,504157,
   143721098630703460750879878985040157213236757691051206719240379762834408953931920667215344886356182389583141028490609016616065879834441003358130814731027393328513736125710336,
   745360835345424791202052824538957129980121657248731403030397338419222492778625422738183865633020795721453583904877418183754972880304022558433363908218348284972560737721719246107200532986475573001032234686591831456483026789462722433982184046886868349862348295154093272737243298411921808438569642139693737,
   173847,6018,1749126⟩

private theorem numeric57 : input57.valid := by decide +kernel

def cut57 : Row := ⟨⟨1,1,0,1⟩, ⟨504157,399535,0,878492⟩, 1749126⟩

theorem bound57 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut57.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input57) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) factor12_17_6HI (by decide +kernel) numeric57 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 878492 + min (low 8 1000000 n 3) 399535 +
    min (low 8 1000000 n 2) 504157 < 1749126 at h
  simp only [cut57, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor13_21_4HI : Fine.Bound 52 84 16 17251325018155 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,18489512348047,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (52*r) (84*r) (16*r))
    (S:=304) (r:=r) (L:=18489512348047) Sharp.sharp FineCarry13_21_4HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry13_21_4HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(52+84+16))] at h
  exact h

private def input58 : CostRow :=
  ⟨7,3,2,136,136,272,794538,448576,566040,
   4510575436115655187813981595595110156384938402763968446007883663254432269857560051797022963706923685644716449719243322407959363216943664936779776,
   4388380306031191186347040167579407224376320827147023920957306486949712203061355622375754513960718486075526561323598431230031728743218144209631634068812171122853524867417980410865357554270311381931797958580094449747228083267546366781385164919471731392956917949177,
   208103,4369,1808752⟩

private theorem numeric58 : input58.valid := by decide +kernel

def cut58 : Row := ⟨⟨1,1,0,1⟩, ⟨566040,448576,0,794538⟩, 1808752⟩

theorem bound58 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut58.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input58) (Y:=49) (W:=5)
    (i:=1) (j:=0) (l:=2) factor13_21_4HI (by decide +kernel) numeric58 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 794538 + min (low 8 1000000 n 3) 448576 +
    min (low 8 1000000 n 2) 566040 < 1808752 at h
  simp only [cut58, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor14_24_3HI : Fine.Bound 56 96 12 22586600829641 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,24207719378110,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (96*r) (12*r))
    (S:=328) (r:=r) (L:=24207719378110) Sharp.sharp FineCarry14_24_3HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry14_24_3HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+96+12))] at h
  exact h

private def input59 : CostRow :=
  ⟨7,3,2,136,152,304,756500,477348,602346,
   84670967119859564260800820843865733334021064098915997638521675855032000593213176395294622294893809909939614993772656142251931309040749807333904660561920,
   787229469403337755329585140894852863938830445738551533189849460197870191415320253312601254028056692616835325927054356842013337831404062445473990162935722364443380666879657531219045697597370511605323499945471653999706747071724610464579292832290677964441723179022829477051730932859,
   198140,4878,1835726⟩

private theorem numeric59 : input59.valid := by decide +kernel

def cut59 : Row := ⟨⟨1,1,0,1⟩, ⟨602346,477348,0,756500⟩, 1835726⟩

theorem bound59 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut59.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input59) (Y:=49) (W:=8)
    (i:=1) (j:=0) (l:=2) factor14_24_3HI (by decide +kernel) numeric59 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 756500 + min (low 8 1000000 n 3) 477348 +
    min (low 8 1000000 n 2) 602346 < 1835726 at h
  simp only [cut59, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor16_27_4HI : Fine.Bound 48 81 12 1815567210877 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1945876756070,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (48*r) (81*r) (12*r))
    (S:=282) (r:=r) (L:=1945876756070) Sharp.sharp FineCarry16_27_4HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry16_27_4HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(48+81+12))] at h
  exact h

private def input60 : CostRow :=
  ⟨7,3,2,120,129,258,765935,464860,586588,
   2526366762995878968819346950698121177811781401236429009793616791348735928396299197186226992552084888913085681536236416657040829579264,
   3088089744847485985733564592587657368399842255772295857674327643914976250308923523492842890642815492210711147055508495751389155617276579477546352707148890096144983769281076947056822417618622763985975856092905598381137251371003128291612648646,
   227359,3690,1816362⟩

private theorem numeric60 : input60.valid := by decide +kernel

def cut60 : Row := ⟨⟨1,1,0,1⟩, ⟨586588,464860,0,765935⟩, 1816362⟩

theorem bound60 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut60.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input60) (Y:=49) (W:=7)
    (i:=1) (j:=0) (l:=2) factor16_27_4HI (by decide +kernel) numeric60 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 765935 + min (low 8 1000000 n 3) 464860 +
    min (low 8 1000000 n 2) 586588 < 1816362 at h
  simp only [cut60, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor27_48_4TC : Fine.Bound 54 96 8 459388888159 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,492360819313,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (96*r) (8*r))
    (S:=316) (r:=r) (L:=492360819313) Sharp.sharp FineCarry27_48_4TC.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry27_48_4TC.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+96+8))] at h
  exact h

private def input61 : CostRow :=
  ⟨7,3,2,124,150,300,734385,501551,632887,
   49390887509364607947997902154321458494820802154932337759823017789664814444828429764317712966409261860744361947377668865386991218080231676968960,
   215041167419631489641289895271560004732347963779100773990728347233457781770103418092282865061620840858809385231418620886309808758054092753098787822448536076042527889656501042599413745627186521668591199963338254217981445658573437187721023909545492290817814545322842661,
   210962,4384,1866474⟩

private theorem numeric61 : input61.valid := by decide +kernel

def cut61 : Row := ⟨⟨1,1,0,1⟩, ⟨632887,501551,0,734385⟩, 1866474⟩

theorem bound61 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut61.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input61) (Y:=49) (W:=12)
    (i:=1) (j:=0) (l:=2) factor27_48_4TC (by decide +kernel) numeric61 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 734385 + min (low 8 1000000 n 3) 501551 +
    min (low 8 1000000 n 2) 632887 < 1866474 at h
  simp only [cut61, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor30_43_15LO : Fine.Bound 60 86 30 35525930506594246369 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,38075749548876242944,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (86*r) (30*r))
    (S:=352) (r:=r) (L:=38075749548876242944) Sharp.sharp FineCarry30_43_15LO.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry30_43_15LO.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+86+30))] at h
  exact h

private def input62 : CostRow :=
  ⟨7,3,2,180,146,292,867500,397256,501282,
   22477690657108236123040515175198607146584675451539906288916757408848608573881445127122772328781851953021168373540698662658454185841249998476983344512161183938905605177073467392,
   1318827311784272121658481849808610444040149510405635741541645676281188082435898319757417424786888101712112469388617777999207053246182344308835641505105006156279011952068715009020318231894890939519733799873132261664737314234801205130981679652324137401554608308798417686454276839239699689329178007731761890459,
   171672,6157,1745760⟩

private theorem numeric62 : input62.valid := by decide +kernel

def cut62 : Row := ⟨⟨1,1,0,1⟩, ⟨501282,397256,0,867500⟩, 1745760⟩

theorem bound62 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut62.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input62) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) factor30_43_15LO (by decide +kernel) numeric62 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 867500 + min (low 8 1000000 n 3) 397256 +
    min (low 8 1000000 n 2) 501282 < 1745760 at h
  simp only [cut62, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor53_96_6TC : Fine.Bound 53 96 6 32179999331 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,34489669308,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (53*r) (96*r) (6*r))
    (S:=310) (r:=r) (L:=34489669308) Sharp.sharp FineCarry53_96_6TC.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry53_96_6TC.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(53+96+6))] at h
  exact h

private def input63 : CostRow :=
  ⟨7,3,2,118,149,298,723697,515920,651019,
   623200001184000874142766629733238788259097639220063997260567226217326878497168385630699107911240471582789328055183984005075476139250548736,
   119542287984115664928227815117755948302796522767513429219246968810550784379912162227376746534322528941884264260548271778527265088025656855529700918953528104730645830313228673031244798345017690875690825829920232459822573468455591163566458218579617656249033758698,
   218462,4138,1887438⟩

private theorem numeric63 : input63.valid := by decide +kernel

def cut63 : Row := ⟨⟨1,1,0,1⟩, ⟨651019,515920,0,723697⟩, 1887438⟩

theorem bound63 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut63.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input63) (Y:=49) (W:=16)
    (i:=1) (j:=0) (l:=2) factor53_96_6TC (by decide +kernel) numeric63 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 723697 + min (low 8 1000000 n 3) 515920 +
    min (low 8 1000000 n 2) 651019 < 1887438 at h
  simp only [cut63, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor54_97_7TC : Fine.Bound 54 97 7 138573660045 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,148519571443,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (54*r) (97*r) (7*r))
    (S:=316) (r:=r) (L:=148519571443) Sharp.sharp FineCarry54_97_7TC.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry54_97_7TC.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(54+97+7))] at h
  exact h

private def input64 : CostRow :=
  ⟨7,3,2,122,151,302,727500,508360,641479,
   5259027214430666664852393574901392206998591571871701290356682158793005044819672421768869577195843139408617353077747066584875691047195288535040,
   76711028437081909736741353359058387660218670627322214150967853438245588850886195746324831184123436497813231484744459985288152806569957624262160054257531726871987738167325504084001726564578149439578649607056624442039455229327729288796493701585148010141612537070769169,
   212410,4347,1876126⟩

private theorem numeric64 : input64.valid := by decide +kernel

def cut64 : Row := ⟨⟨1,1,0,1⟩, ⟨641479,508360,0,727500⟩, 1876126⟩

theorem bound64 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut64.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input64) (Y:=49) (W:=14)
    (i:=1) (j:=0) (l:=2) factor54_97_7TC (by decide +kernel) numeric64 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 727500 + min (low 8 1000000 n 3) 508360 +
    min (low 8 1000000 n 2) 641479 < 1876126 at h
  simp only [cut64, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor55_97_9HI : Fine.Bound 55 97 9 1221321772687 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1308980265184,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (55*r) (97*r) (9*r))
    (S:=322) (r:=r) (L:=1308980265184) Sharp.sharp FineCarry55_97_9HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry55_97_9HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(55+97+9))] at h
  exact h

private def input65 : CostRow :=
  ⟨7,3,2,128,152,304,739070,495496,625247,
   230694781174760663782509737761751681297682212133244616052529863142881194102704620572882296604386506194814646814789157229496081266529358197777498112,
   123713423637769671346564819042735307618810907047935501340408257273191363634311338968113233650263780692224587416637437465771344274900555876857646504606437049563651310047218423071615485448170605481128064127720449094524674538197506516762319129376000657955939123619427867846431,
   205673,4590,1859034⟩

private theorem numeric65 : input65.valid := by decide +kernel

def cut65 : Row := ⟨⟨1,1,0,1⟩, ⟨625247,495496,0,739070⟩, 1859034⟩

theorem bound65 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut65.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input65) (Y:=49) (W:=11)
    (i:=1) (j:=0) (l:=2) factor55_97_9HI (by decide +kernel) numeric65 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 739070 + min (low 8 1000000 n 3) 495496 +
    min (low 8 1000000 n 2) 625247 < 1859034 at h
  simp only [cut65, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor56_101_7HI : Fine.Bound 56 101 7 190629956422 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,204312128458,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (101*r) (7*r))
    (S:=328) (r:=r) (L:=204312128458) Sharp.sharp FineCarry56_101_7HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry56_101_7HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+101+7))] at h
  exact h

private def input66 : CostRow :=
  ⟨7,3,2,126,157,314,725500,510373,644019,
   590183018968068668884740440070074438623082094017714026972352540177833040679934344343001310185427038766565506140363402395178951393037161481247916032,
   685284763628977783727687020758683085853866655970993712077401581606102222193914568541179225419389854039760593666787512595288332756268456841719836251392600701241093032038869136918654911467780484909661802374347178496584884198328778779060623786664474156513663390560979203530496923,
   205101,4663,1879372⟩

private theorem numeric66 : input66.valid := by decide +kernel

def cut66 : Row := ⟨⟨1,1,0,1⟩, ⟨644019,510373,0,725500⟩, 1879372⟩

theorem bound66 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut66.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input66) (Y:=49) (W:=14)
    (i:=1) (j:=0) (l:=2) factor56_101_7HI (by decide +kernel) numeric66 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 725500 + min (low 8 1000000 n 3) 510373 +
    min (low 8 1000000 n 2) 644019 < 1879372 at h
  simp only [cut66, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor57_100_10TC : Fine.Bound 57 100 10 13782321859552 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,14771526821202,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (57*r) (100*r) (10*r))
    (S:=334) (r:=r) (L:=14771526821202) Sharp.sharp FineCarry57_100_10TC.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry57_100_10TC.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(57+100+10))] at h
  exact h

private def input67 : CostRow :=
  ⟨7,3,2,134,157,314,742059,490857,619392,
   404236173470727079748112589337978038554922862537642305505414287619025624137366728095220564358921558066716772275521483140528369927825411252118391686692864,
   2081573680664255359786856625555902144734150977900134644484529455024468322588241458330992442381845194582721382624528434181000916371168404583793937654886786634370619757210808995558532081366726050774921817812420734963398464315837829072403992679360098414815493036060402760862584827727692,
   197258,4958,1849985⟩

private theorem numeric67 : input67.valid := by decide +kernel

def cut67 : Row := ⟨⟨1,1,0,1⟩, ⟨619392,490857,0,742059⟩, 1849985⟩

theorem bound67 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut67.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input67) (Y:=49) (W:=10)
    (i:=1) (j:=0) (l:=2) factor57_100_10TC (by decide +kernel) numeric67 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 742059 + min (low 8 1000000 n 3) 490857 +
    min (low 8 1000000 n 2) 619392 < 1849985 at h
  simp only [cut67, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor58_100_11TC : Fine.Bound 58 100 11 13350097955714 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,14308280711195,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (58*r) (100*r) (11*r))
    (S:=338) (r:=r) (L:=14308280711195) Sharp.sharp FineCarry58_100_11TC.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry58_100_11TC.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(58+100+11))] at h
  exact h

private def input68 : CostRow :=
  ⟨7,3,2,138,158,316,753993,487379,615004,
   47248603137177172211144425700198062336139084727158309980250266482596842855072193824687854021957014497101907678785760742920436207171222608700231110881181696,
   54048358794195538306007086239353315306063022782821954357799151647594995004475672710627885429027573245103540569685729021472467438715860451617154617747787004248745586562800454542375232278522680006516603257388240522197147972855872499756231699830015690749764147480147326282823468527110981045,
   194621,5100,1853794⟩

private theorem numeric68 : input68.valid := by decide +kernel

def cut68 : Row := ⟨⟨1,1,0,1⟩, ⟨615004,487379,0,753993⟩, 1853794⟩

theorem bound68 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut68.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input68) (Y:=49) (W:=9)
    (i:=1) (j:=0) (l:=2) factor58_100_11TC (by decide +kernel) numeric68 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 753993 + min (low 8 1000000 n 3) 487379 +
    min (low 8 1000000 n 2) 615004 < 1853794 at h
  simp only [cut68, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor58_90_29 : Fine.Bound 58 90 29 316227767599748743573 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,338924529430504931328,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (58*r) (90*r) (29*r))
    (S:=354) (r:=r) (L:=338924529430504931328) Sharp.sharp FineCarry58_90_29.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry58_90_29.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(58+90+29))] at h
  exact h

private def input69 : CostRow :=
  ⟨7,3,2,174,148,296,816228,391963,494603,
   1426196582074699220123328654615597964028488980453037721474057203582285702111209825345194632094534324631119973280442644115287312440085549172036602165611078440155311804878579369508864,
   1524934782421585672325599137778168651956302910011613351344822186377050330011390992928895792870784529840949360043112621945946467284683335486904315838776799001114540592933971950425695465560394996699720433076077602211112873435854890530357136987903859237822559159520280268641834020130517778451428459386264428471,
   167095,6327,1699573⟩

private theorem numeric69 : input69.valid := by decide +kernel

def cut69 : Row := ⟨⟨1,1,0,1⟩, ⟨494603,391963,0,816228⟩, 1699573⟩

theorem bound69 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut69.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input69) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) factor58_90_29 (by decide +kernel) numeric69 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 816228 + min (low 8 1000000 n 3) 391963 +
    min (low 8 1000000 n 2) 494603 < 1699573 at h
  simp only [cut69, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor58_92_23TB : Fine.Bound 58 92 23 1043038979765838715 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1117901498903955584,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (58*r) (92*r) (23*r))
    (S:=346) (r:=r) (L:=1117901498903955584) Sharp.sharp FineCarry58_92_23TB.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry58_92_23TB.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(58+92+23))] at h
  exact h

private def input70 : CostRow :=
  ⟨7,3,2,162,150,300,803876,420230,530271,
   202853616631321176099999391270792864441573874297408519035112645660468294908212417530263509948667191625084481819351316532983834429783357730213307780073356370964720830644224,
   13831471075979248750914151350822654003590859874257386703257782481558825647242967721962259055069564653908953028294695927721908809243844747866686845593733488787664509685428933970676452182915674658704854131188465177571964671507459387573041102087328970093562599412057940278274541217275079655825643464812,
   176757,5830,1750617⟩

private theorem numeric70 : input70.valid := by decide +kernel

def cut70 : Row := ⟨⟨1,1,0,1⟩, ⟨530271,420230,0,803876⟩, 1750617⟩

theorem bound70 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut70.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input70) (Y:=49) (W:=4)
    (i:=1) (j:=0) (l:=2) factor58_92_23TB (by decide +kernel) numeric70 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 803876 + min (low 8 1000000 n 3) 420230 +
    min (low 8 1000000 n 2) 530271 < 1750617 at h
  simp only [cut70, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor59_108_6 : Fine.Bound 59 108 6 371375759154 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,398030683291,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (59*r) (108*r) (6*r))
    (S:=346) (r:=r) (L:=398030683291) Sharp.sharp FineCarry59_108_6.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry59_108_6.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(59+108+6))] at h
  exact h

private def input71 : CostRow :=
  ⟨7,3,2,130,167,334,716950,519976,656137,
   1722831029891745799311440940993067828839937957103170568974367714053504888692362039463282726368640800730184207360678108789660663735342464301477893974786048,
   37598789849204629047668208460220233800109393070911856511912231600946128666482800255203485492894261966255537620027553098742699949351535326005978445638169686184493718353256916931029381699711271158549543318930109569603362999866917312535962653201850909051449208793347662134222905615155991459959,
   196448,5101,1889741⟩

private theorem numeric71 : input71.valid := by decide +kernel

def cut71 : Row := ⟨⟨1,1,0,1⟩, ⟨656137,519976,0,716950⟩, 1889741⟩

theorem bound71 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut71.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input71) (Y:=49) (W:=19)
    (i:=1) (j:=0) (l:=2) factor59_108_6 (by decide +kernel) numeric71 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 716950 + min (low 8 1000000 n 3) 519976 +
    min (low 8 1000000 n 2) 656137 < 1889741 at h
  simp only [cut71, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor60_107_8TC : Fine.Bound 60 107 8 2409144763098 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,2582057424497,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (107*r) (8*r))
    (S:=350) (r:=r) (L:=2582057424497) Sharp.sharp FineCarry60_107_8TC.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry60_107_8TC.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+107+8))] at h
  exact h

private def input72 : CostRow :=
  ⟨7,3,2,136,167,334,732000,507469,640355,
   10297874468151951088334600100338814717669815364834418761913748896715187808978035531849427018595842351096459312656600403284294064647857181991357674337832271872,
   7382150419866363998913214648207488164476672242435003119501964566393315689305404935396209929382811018803412690720265661884189274831177247879842174049647058043345439985583201073197320994007698411742887698680875767057755696137945683076228930359460267718540135076968038666174967787450152047089934440,
   191723,5318,1878000⟩

private theorem numeric72 : input72.valid := by decide +kernel

def cut72 : Row := ⟨⟨1,1,0,1⟩, ⟨640355,507469,0,732000⟩, 1878000⟩

theorem bound72 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut72.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input72) (Y:=49) (W:=13)
    (i:=1) (j:=0) (l:=2) factor60_107_8TC (by decide +kernel) numeric72 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 732000 + min (low 8 1000000 n 3) 507469 +
    min (low 8 1000000 n 2) 640355 < 1878000 at h
  simp only [cut72, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor60_99_17HI : Fine.Bound 60 99 17 2967688646338022 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,3180689936215347,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (99*r) (17*r))
    (S:=352) (r:=r) (L:=3180689936215347) Sharp.sharp FineCarry60_99_17HI.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry60_99_17HI.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+99+17))] at h
  exact h

private def input73 : CostRow :=
  ⟨7,3,2,154,159,318,780519,454968,574106,
   55174696701609997889529766568524009622714821346463838275396368311561511839412503466687586970213436710215589952951984177778284842378857567252882890935847248857564971008,
   44420969132874574270391554397474871694329911186719014864128826734962101210928354929138332187389666218459340531508634831025654016594634601787053256862872508506829854229319954559754057794671018505401772442294771924642148972237065797939586374884885404057858332851888926993805248217759051134639217330829937,
   180536,5772,1809082⟩

private theorem numeric73 : input73.valid := by decide +kernel

def cut73 : Row := ⟨⟨1,1,0,1⟩, ⟨574106,454968,0,780519⟩, 1809082⟩

theorem bound73 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut73.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input73) (Y:=49) (W:=6)
    (i:=1) (j:=0) (l:=2) factor60_99_17HI (by decide +kernel) numeric73 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 780519 + min (low 8 1000000 n 3) 454968 +
    min (low 8 1000000 n 2) 574106 < 1809082 at h
  simp only [cut73, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

private theorem factor8_10_5LO : Fine.Bound 56 70 35 767089589309042780 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,822146265209295872,by decide +kernel,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (70*r) (35*r))
    (S:=322) (r:=r) (L:=822146265209295872) Sharp.sharp FineCarry8_10_5LO.upper
    ((show 150000 ≤ 150000 by decide).trans hr) ?_
  intro q hq
  have h := FineCarry8_10_5LO.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+70+35))] at h
  exact h

private def input74 : CostRow :=
  ⟨7,3,2,182,126,252,958140,374498,472564,
   33679792308264981825721997900576267885336791998780360237168651525883156674278386246632914882616360194789673853851216923600260784606881344195489885415610226049024,
   2016101117595548964805910765609542623532867554572909589933183468016427950750498885332802424998806560822501472078406700862687793645571678626155430855957052684672710398380989855797180873427920710843614086105585903308429942695196877842470393918724572264518277343722797423677423380907009,
   187525,5215,1758617⟩

private theorem numeric74 : input74.valid := by decide +kernel

def cut74 : Row := ⟨⟨1,1,0,1⟩, ⟨472564,374498,0,958140⟩, 1758617⟩

theorem bound74 {n t : ℕ} (hn : JointSlots.Input n ⟨2,0,t,1⟩) :
    cut74.holds (levels n) := by
  obtain ⟨e2,h2⟩ := AP.Flip.transfer (p:=2) (t:=2) hn.hn14 (by decide) (by decide) hn.h2
  obtain ⟨e3,h3⟩ := AP.Flip.transfer (p:=3) (t:=0) hn.hn14 (by decide) (by decide) hn.h3
  obtain ⟨e7,h7⟩ := AP.Flip.transfer (p:=7) (t:=1) hn.hn14 (by decide) (by decide) hn.h7
  have h := AP.Interval.Fine.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input74) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) factor8_10_5LO (by decide +kernel) numeric74 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 958140 + min (low 8 1000000 n 3) 374498 +
    min (low 8 1000000 n 2) 472564 < 1758617 at h
  simp only [cut74, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self, e2, e3, e7]
  clear * - h
  omega

end Erdos699.Peaks.Eight.FineRows
