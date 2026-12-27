module

public import Erdos699.EightEarlyAPOddShift
public import Erdos699.EightEarlyAPTrimBound
public import Erdos699.EightEvenMask12_19_3
public import Erdos699.EightEvenMask12_21_1
public import Erdos699.EightEvenMask13_17_4
public import Erdos699.EightEvenMask14_20_7
public import Erdos699.EightEvenMask17_20_10
public import Erdos699.EightEvenMask5_6_3
public import Erdos699.EightEvenMask8_11_4
public import Erdos699.EightEvenMask8_12_3
public import Erdos699.EightProductCore

/-!
# Estimates with 7 at the midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Road2001
open Slots Nine Nine.Combine Fourteen ProductBound

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

open AP AP.Interval Erdos699.Seven.Analytic Finset

set_option Elab.async false

private theorem short_top {n p t : ℕ} (hn : 14 ≤ n) (hp : p.Prime)
    (ht : t < 8) (hd : top n 9 p ∣ n-t) :
    top n 8 p ∣ n-t ∧ low 9 1000000 n p = low 8 1000000 n p := by
  have he : depth n 9 p = depth n 8 p := by
    apply le_antisymm
    · exact ((hp.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd).trans
        (le_sup (f:=fun s => (n-s).factorization p) (mem_range.mpr ht))
    exact Finset.sup_le (fun s hs => le_sup
      (f:=fun u => (n-u).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
  constructor
  · unfold top at hd ⊢
    rwa [he] at hd
  · unfold low levelAt top
    rw [he]

private theorem midBound13_17_4 : Trim.Bound 65 85 20 5388670543887096 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,10777341087774192,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (65*r) (85*r) (20*r))
    (S:=340) (r:=r) (L:=10777341087774192) Sharp.sharp EvenCarry13_17_4.upper hr ?_
  intro q hq
  have h := EvenCarry13_17_4.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(65+85+20))] at h
  exact h

private def input21 : CostRow :=
  ⟨7,5,2,340,300,450,855287,624174,403225,
   890174523997805510182405032089529076025585727525188108123189850752819588467419937977492575565090690976879625040943342123420137917201444370589650016193782003917505396697097196783721784551976516371535440152246562095942758286762308832680692025406461075834520189817336560687178318090673594242442715164651268241323796001507937664641622081536,
   27922075052528479526560156718676339405652645228290223329651245820250966408440227047562962442372561366198465303121836234845904563315218003930639948472172841887459945296770075291440329877290729678112422735047175314611941499102408233976597419540543902685112200959229779679908676440784078007119021562101426444589303661551926236935435980828319154662708895155051993179119996372471502104647030619490423487910431398369302237689487414875095300717762193678179302154175559401392040042257987023878796855749960558302511249384384822407198819590941867474538979518187731634089284078948261608147611203419000,
   89605,22299,1754588⟩

private theorem valid21 : input21.valid := by decide +kernel

def cut21 : Row := ⟨⟨1,0,1,1⟩, ⟨403225,0,624174,855287⟩, 1754588⟩

theorem bound21 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (_d3 : top n 9 3 ∣ n-0)
    (d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut21.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h5,e5⟩ := short_top hn.hn14 (by decide) (by decide) d5
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨600,49,7,5,2,2,3⟩) (u:=input21) (Y:=2401) (W:=4)
    (i:=1) (j:=0) (l:=2) midBound13_17_4 (by decide +kernel) valid21 hn.large
    (by decide) (by decide) (by decide) h7 h5 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 855287 + min (low 8 1000000 n 5) 624174 +
    min (low 8 1000000 n 2) 403225 < 1754588 at h
  simp only [cut21, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e5, e7]
  clear * - h
  omega

private theorem midBound5_6_3 : Trim.Bound 60 72 36 3990318386883905536 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,7980636773767811072,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (72*r) (36*r))
    (S:=336) (r:=r) (L:=7980636773767811072) Sharp.sharp EvenCarry5_6_3.upper hr ?_
  intro q hq
  have h := EvenCarry5_6_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+72+36))] at h
  exact h

private def input22 : CostRow :=
  ⟨7,5,2,384,264,396,931740,529809,342264,
   1957514479771106223105036599014583257892346039790105569606252722269430329474942666297179646021055097354107024219952289489422688267361156820810675740486740021954063135087379905699513062304510540787585689988538493506819768898394678354849540229001600731036794943035992443891993683312500863939617462674237671598801479461402705384469699789101345508687872,
   14433056059898928146054850286521190659883825165424675779790681722457510689142466354715327069938897919356420110565147436096665391684021476197442612524240047970485096166601498958663478756550321051865128836815712161234873187872144846543715364013261798511885408963238454563711312978500842499854883668199712231275688265693035378340430733965942462829431339194390440322269249736010394252641119327625242622639719587680163835191197752432485830560231738895478817452074026169242897583021031888342424660919708825410814221206766094175797823069723630480831572165080949092021887864932303838547757,
   86430,22762,1665748⟩

private theorem valid22 : input22.valid := by decide +kernel

def cut22 : Row := ⟨⟨1,0,1,1⟩, ⟨342264,0,529809,931740⟩, 1665748⟩

theorem bound22 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (_d3 : top n 9 3 ∣ n-0)
    (d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut22.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h5,e5⟩ := short_top hn.hn14 (by decide) (by decide) d5
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨600,49,7,5,2,2,3⟩) (u:=input22) (Y:=2401) (W:=2)
    (i:=1) (j:=0) (l:=2) midBound5_6_3 (by decide +kernel) valid22 hn.large
    (by decide) (by decide) (by decide) h7 h5 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 931740 + min (low 8 1000000 n 5) 529809 +
    min (low 8 1000000 n 2) 342264 < 1665748 at h
  simp only [cut22, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e5, e7]
  clear * - h
  omega

private theorem midBound12_21_1 : Trim.Bound 60 105 5 1107458150 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,2214916301,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (105*r) (5*r))
    (S:=340) (r:=r) (L:=2214916301) Sharp.sharp EvenCarry12_21_1.upper hr ?_
  intro q hq
  have h := EvenCarry12_21_1.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+105+5))] at h
  exact h

private def input23 : CostRow :=
  ⟨7,3,2,130,165,330,744808,533711,673469,
   3196670515523576044934755563308202297086564498088930458479776726656380660551439995003193449537015778467662777468320381844938727095591204153641140224,
   740370545722020604142092743875623060837369260280271240475128731234474339943866969312936188654778951967283708394829225194955720124146917186660240649868551553921312307662383177446080058414039785305993302879127460780063109618310153542457456959577906070597001082707668614310440051577785861463,
   204081,4882,1951606⟩

private theorem valid23 : input23.valid := by decide +kernel

def cut23 : Row := ⟨⟨1,1,0,1⟩, ⟨673469,533711,0,744808⟩, 1951606⟩

theorem bound23 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (_d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut23.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h3,e3⟩ := short_top hn.hn14 (by decide) (by decide) d3
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input23) (Y:=49) (W:=21)
    (i:=1) (j:=0) (l:=2) midBound12_21_1 (by decide +kernel) valid23 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 744808 + min (low 8 1000000 n 3) 533711 +
    min (low 8 1000000 n 2) 673469 < 1951606 at h
  simp only [cut23, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

private theorem midBound12_19_3 : Trim.Bound 60 95 15 64036920184838 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,128073840369677,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (60*r) (95*r) (15*r))
    (S:=340) (r:=r) (L:=128073840369677) Sharp.sharp EvenCarry12_19_3.upper hr ?_
  intro q hq
  have h := EvenCarry12_19_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(60+95+15))] at h
  exact h

private def input24 : CostRow :=
  ⟨7,3,2,150,155,310,805168,469730,592734,
   27459190640522438859927603196325572869077741200573221637577853836742172733590624208490238562645818219909185245565923432148487951998866575250296113164460228608,
   126069300317627267807100936844838418433466260057187556736040312840158776251031018773138267617479573523478912691766621570441296976136151946132854327043364302486867032855280646568669061135459140766722410892356919111790961794740642247839515143301336018023960329983324184321948304892522565914023497,
   191204,5302,1861692⟩

private theorem valid24 : input24.valid := by decide +kernel

def cut24 : Row := ⟨⟨1,1,0,1⟩, ⟨592734,469730,0,805168⟩, 1861692⟩

theorem bound24 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (_d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut24.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h3,e3⟩ := short_top hn.hn14 (by decide) (by decide) d3
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input24) (Y:=49) (W:=6)
    (i:=1) (j:=0) (l:=2) midBound12_19_3 (by decide +kernel) valid24 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 805168 + min (low 8 1000000 n 3) 469730 +
    min (low 8 1000000 n 2) 592734 < 1861692 at h
  simp only [cut24, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

private theorem midBound8_12_3 : Trim.Bound 56 84 21 3550720910661493 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,7101441821322986,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (84*r) (21*r))
    (S:=322) (r:=r) (L:=7101441821322986) Sharp.sharp EvenCarry8_12_3.upper hr ?_
  intro q hq
  have h := EvenCarry8_12_3.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+84+21))] at h
  exact h

private def input25 : CostRow :=
  ⟨7,3,2,154,140,280,836233,429196,541586,
   429049853758163107186368799942587076079339706258956588087153966199096448962353503257659977541340909686081019461967553627320124249982290238285876768194691072,
   8740658795727903518296330537155760538782119301291199959608905508511544269920930631141521567669721430407783495720564900629544837423357938417974025018716102434405834457601000605108164597469357008622356101571387395703307093174245925547877755617184321783141292866906289163005390327151,
   193423,5015,1798745⟩

private theorem valid25 : input25.valid := by decide +kernel

def cut25 : Row := ⟨⟨1,1,0,1⟩, ⟨541586,429196,0,836233⟩, 1798745⟩

theorem bound25 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (_d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut25.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h3,e3⟩ := short_top hn.hn14 (by decide) (by decide) d3
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input25) (Y:=49) (W:=4)
    (i:=1) (j:=0) (l:=2) midBound8_12_3 (by decide +kernel) valid25 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 836233 + min (low 8 1000000 n 3) 429196 +
    min (low 8 1000000 n 2) 541586 < 1798745 at h
  simp only [cut25, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

private theorem midBound14_20_7 : Trim.Bound 56 80 28 646171647340317440 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,1292343294680634880,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (80*r) (28*r))
    (S:=328) (r:=r) (L:=1292343294680634880) Sharp.sharp EvenCarry14_20_7.upper hr ?_
  intro q hq
  have h := EvenCarry14_20_7.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+80+28))] at h
  exact h

private def input26 : CostRow :=
  ⟨7,3,2,168,136,272,857519,391918,494545,
   3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624,
   1392439840843710310221696712431797958989713760638213408517132540722383867313232078560325529380585106486877535664551900312880404840477724999292542582924520548564783920742511387919391668964952109487821894415820301887000288079565192128821189791304994985272464913663197831627728434219958534650,
   181818,5485,1740361⟩

private theorem valid26 : input26.valid := by decide +kernel

def cut26 : Row := ⟨⟨1,1,0,1⟩, ⟨494545,391918,0,857519⟩, 1740361⟩

theorem bound26 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (_d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut26.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h3,e3⟩ := short_top hn.hn14 (by decide) (by decide) d3
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input26) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) midBound14_20_7 (by decide +kernel) valid26 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 857519 + min (low 8 1000000 n 3) 391918 +
    min (low 8 1000000 n 2) 494545 < 1740361 at h
  simp only [cut26, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

private theorem midBound8_11_4 : Trim.Bound 56 77 28 285229369720571680 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,570458739441143360,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (56*r) (77*r) (28*r))
    (S:=322) (r:=r) (L:=570458739441143360) Sharp.sharp EvenCarry8_11_4.upper hr ?_
  intro q hq
  have h := EvenCarry8_11_4.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(56+77+28))] at h
  exact h

private def input27 : CostRow :=
  ⟨7,3,2,168,133,266,883212,394756,498127,
   56236422431789954785131731346074773235871213978773957913759444657647969758393598378988008576298635714374011382919011189040103325693678746112606439760814548189184,
   14261867228765573446989522705212577023756197004486887097916946792319109059360721385157991333123470115262962569113483724367358390087117523767553184428815216690174609998708906435942427301525116229629122244389280085989877971871963211775340268421305003251283206673280601788646743369568071,
   187265,5237,1761467⟩

private theorem valid27 : input27.valid := by decide +kernel

def cut27 : Row := ⟨⟨1,1,0,1⟩, ⟨498127,394756,0,883212⟩, 1761467⟩

theorem bound27 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (_d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut27.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h3,e3⟩ := short_top hn.hn14 (by decide) (by decide) d3
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input27) (Y:=49) (W:=3)
    (i:=1) (j:=0) (l:=2) midBound8_11_4 (by decide +kernel) valid27 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 883212 + min (low 8 1000000 n 3) 394756 +
    min (low 8 1000000 n 2) 498127 < 1761467 at h
  simp only [cut27, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

private theorem midBound17_20_10 : Trim.Bound 51 60 30 5939552738406599 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,11879105476813198,by decide,?_⟩
  intro r hr
  refine Sharp.weighted_gain (f:=shifted (51*r) (60*r) (30*r))
    (S:=282) (r:=r) (L:=11879105476813198) Sharp.sharp EvenCarry17_20_10.upper hr ?_
  intro q hq
  have h := EvenCarry17_20_10.checked (r:=r) hq
  rw [Mask.hit_eq (by decide : 0 < 2*(51+60+30))] at h
  exact h

private def input28 : CostRow :=
  ⟨7,3,2,162,111,222,997349,385813,486842,
   186070713419675363980626894819329160794532188335953423432061490990243657757029868371504908982723472783555205531204141550984858016925351936,
   75806020987767166540242045876337793388294697304402435804783312809088407431901387533695439500569310614500959860395340243656530669649442341307556362915585418946514143991916898589328406740920271906754546848356918050141852133126070500120609566739619923,
   219298,3938,1805795⟩

private theorem valid28 : input28.valid := by decide +kernel

def cut28 : Row := ⟨⟨1,1,0,1⟩, ⟨486842,385813,0,997349⟩, 1805795⟩

theorem bound28 {n : ℕ} (hn : Facts n 3 5)
    (d2 : top n 9 2 ∣ n-2) (d3 : top n 9 3 ∣ n-0)
    (_d5 : top n 9 5 ∣ n-0) (d7 : top n 9 7 ∣ n-1) :
    cut28.holds (levels n) := by
  obtain ⟨h2,e2⟩ := short_top hn.hn14 (by decide) (by decide) d2
  obtain ⟨h3,e3⟩ := short_top hn.hn14 (by decide) (by decide) d3
  obtain ⟨h7,e7⟩ := short_top hn.hn14 (by decide) (by decide) d7
  have h := Trim.sound (s:=⟨12,-7,7,3,1,1,2⟩) (u:=input28) (Y:=49) (W:=2)
    (i:=1) (j:=0) (l:=2) midBound17_20_10 (by decide +kernel) valid28 hn.large
    (by decide) (by decide) (by decide) h7 h3 h2 (by decide) (by decide)
  change min (low 8 1000000 n 7) 997349 + min (low 8 1000000 n 3) 385813 +
    min (low 8 1000000 n 2) 486842 < 1805795 at h
  simp only [cut28, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, e2, e3, e7]
  clear * - h
  omega

end Erdos699.Peaks.Eight.Road2001
