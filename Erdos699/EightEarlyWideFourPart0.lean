module

public import Erdos699.EightAPEven

/-!
# Estimates using the middle prime 2
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.WideFour
open Slots Nine AP
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 200000
set_option maxRecDepth 16000

def bound5 : CostRow :=
  ⟨2,3,7,88,120,60,374468,809342,716771,
   55213970774324510299478046898216203619608871777363092441300193790394368,
   46723750265308936988055839111239022087565564384611422469958832157867286617938581519518341022115304377659740458766493497773437500000000,
   425531,1138,1889540⟩

theorem bound5_valid : bound5.valid := by decide +kernel

theorem bound5_ready : bound5.ready :=
  ready8 (A:=63) (D:=3) (m:=19) (k:=41) bound5_valid (by decide +kernel)

theorem bound5_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 374468 + min (L 3) 809342 + min (L 7) 716771 < 1889540 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound5_valid bound5_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound5] at ht
    exact ht

def bound9 : CostRow :=
  ⟨2,3,7,122,120,60,476562,742951,657973,
   115792089237316195423570985008687907853269984665640564039457584007913129639936,
   240912713692835835844119598211333471739091454618869954424403528264563922711331737802834993064773614274282629052643276351277042237440000000000000,
   390624,1322,1860569⟩

theorem bound9_valid : bound9.valid := by decide +kernel

theorem bound9_ready : bound9.ready :=
  ready8 (A:=67) (D:=7) (m:=20) (k:=40) bound9_valid (by decide +kernel)

theorem bound9_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 476562 + min (L 3) 742951 + min (L 7) 657973 < 1860569 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound9_valid bound9_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound9] at ht
    exact ht

def bound10 : CostRow :=
  ⟨2,3,7,134,120,60,496296,704427,623856,
   1897137590064188545819787018382342682267975428761855001222473056385648716020711424,
   9410400301763252152429218924675668477414639475396093065486868470202083873411090317818843150441098695355604419268840308933435635556381697184490293618,
   370370,1436,1820590⟩

theorem bound10_valid : bound10.valid := by decide +kernel

theorem bound10_ready : bound10.ready :=
  ready8 (A:=69) (D:=9) (m:=20) (k:=40) bound10_valid (by decide +kernel)

theorem bound10_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 496296 + min (L 3) 704427 + min (L 7) 623856 < 1820590 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound10_valid bound10_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound10] at ht
    exact ht

def bound16 : CostRow :=
  ⟨2,3,7,156,120,60,563176,686626,608091,
   242833611528216133864932738352939863330300854881517440156476551217363035650651062272,
   1242172027914860235989005532990519997882280419830508075775153301673078077337843075695262841152756174283591080103223802306771637646621267848069120000000000,
   361010,1520,1835991⟩

theorem bound16_valid : bound16.valid := by decide +kernel

theorem bound16_ready : bound16.ready :=
  ready8 (A:=71) (D:=11) (m:=21) (k:=39) bound16_valid (by decide +kernel)

theorem bound16_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 563176 + min (L 3) 686626 + min (L 7) 608091 < 1835991 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound16_valid bound16_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound16] at ht
    exact ht

def bound17 : CostRow :=
  ⟨2,3,7,168,120,60,577319,653592,578836,
   3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448,
   54575912571063251139080963667851848885423985001774250489403820366280961657300821402611736436320773166671318768809643038389178022656141796779036965008682100727,
   343642,1642,1800662⟩

theorem bound17_valid : bound17.valid := by decide +kernel

theorem bound17_ready : bound17.ready :=
  ready8 (A:=73) (D:=13) (m:=21) (k:=39) bound17_valid (by decide +kernel)

theorem bound17_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 577319 + min (L 3) 653592 + min (L 7) 578836 < 1800662 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound17_valid bound17_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound17] at ht
    exact ht

def bound26 : CostRow :=
  ⟨2,3,7,202,120,60,645367,607653,538151,
   16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304192,
   411348366698372918868172488472966206349726121552510186177242443433394262248893416819888709711425865489317524477923469943896747530153129196056293278833817045224652800000,
   319488,1868,1778928⟩

theorem bound26_valid : bound26.valid := by decide +kernel

theorem bound26_ready : bound26.ready :=
  ready8 (A:=77) (D:=17) (m:=22) (k:=38) bound26_valid (by decide +kernel)

theorem bound26_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 645367 + min (L 3) 607653 + min (L 7) 538151 < 1778928 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound26_valid bound26_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound26] at ht
    exact ht

def bound28 : CostRow :=
  ⟨2,3,7,450,300,150,612244,646923,572929,
   180736893357325919804742965901096183254486650358500961579737723575212405143116703993975930943694719806137463391890175780999890999416217020648099397663164550811570949854893831716648452639533025774320471006645409943407034368,
   68530888271899494875383102941224772712141664019323510456187180288070742876767959356978850565622743681128837863170795698669042922405248185830323509271564466380764719528776912406981921365443473563802272472886178313889085953576514195358298092149447462275772551768847267444525319059422274502883012328144860945150797737497120466187110189398450039484992423493195651651687599669824349794272617696101936302072,
   136054,10081,1811644⟩

theorem bound28_valid : bound28.valid := by decide +kernel

theorem bound28_ready : bound28.ready :=
  ready8 (A:=185) (D:=35) (m:=54) (k:=96) bound28_valid (by decide +kernel)

theorem bound28_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 612244 + min (L 3) 646923 + min (L 7) 572929 < 1811644 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound28_valid bound28_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound28] at ht
    exact ht

def bound31 : CostRow :=
  ⟨2,3,7,480,300,150,622568,616716,546178,
   12420144738405671481191835907700020442055088136933572889112416304208407621491015090647027270629171823603901845577048585649372640352918515131554298200329449113635639808166799244402122285052787558602103993549731750007142774830528462848,
   30281679412925749618177985864563972117662723156585842536341355986802438229438615598650344911833414195909363270041675965851955769480535660175367291915773885376653904716739647085169135218911870729750136798511027015285807277977788343903667212757311851331752761623628185729753265391376970127964732064130349599782955357084457335025299596729908316119130775896199321231831957180106582348854446616570852170748147699623610,
   129701,10873,1777230⟩

theorem bound31_valid : bound31.valid := by decide +kernel

theorem bound31_ready : bound31.ready :=
  ready8 (A:=190) (D:=40) (m:=54) (k:=96) bound31_valid (by decide +kernel)

theorem bound31_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 622568 + min (L 3) 616716 + min (L 7) 546178 < 1777230 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound31_valid bound31_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound31] at ht
    exact ht

end Erdos699.Peaks.Eight.WideFour
