module

public import Erdos699.EightAPEven

/-!
# Four-point estimates with asymmetric exponents
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Later
open Slots Nine AP
set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 200000
set_option maxRecDepth 16000

def bound1 : CostRow :=
  ⟨2,3,7,78,128,64,331914,863298,764556,
   55213970774324510299478046898216203619608871777363092441300193790394368,
   163079589782756431732791651522449180329714366914104727199579835513348156170439813833409883910303081750695698889157891824991257336887443031,
   425531,1166,1939621⟩

theorem bound1_valid : bound1.valid := by decide +kernel

theorem bound1_ready : bound1.ready :=
  ready8 (A:=65) (D:=1) (m:=20) (k:=44) bound1_valid (by decide +kernel)

theorem bound1_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 331914 + min (L 3) 863298 + min (L 7) 764556 < 1939621 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound1_valid bound1_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound1] at ht
    exact ht

def bound3 : CostRow :=
  ⟨2,3,7,54,82,41,357615,860708,762261,
   2854495385411919762116571938898990272765493248,
   66457057538098330812400026747279176153970297743496640706700762088868748226710655729343242,
   662251,506,1954057⟩

theorem bound3_valid : bound3.valid := by decide +kernel

theorem bound3_ready : bound3.ready :=
  ready8 (A:=42) (D:=1) (m:=13) (k:=28) bound3_valid (by decide +kernel)

theorem bound3_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 357615 + min (L 3) 860708 + min (L 7) 762261 < 1954057 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound3_valid bound3_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound3] at ht
    exact ht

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

def bound8 : CostRow :=
  ⟨2,3,7,110,120,60,456431,789192,698926,
   3533694129556768659166595001485837031654967793751237916243212402585239552,
   4543318894164701845328609543435151259127770647448799242403723872222714386858334039111890168104940619014525162939882666013290205479067072106,
   414937,1207,1911250⟩

theorem bound8_valid : bound8.valid := by decide +kernel

theorem bound8_ready : bound8.ready :=
  ready8 (A:=65) (D:=5) (m:=20) (k:=40) bound8_valid (by decide +kernel)

theorem bound8_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 456431 + min (L 3) 789192 + min (L 7) 698926 < 1911250 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound8_valid bound8_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound8] at ht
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

def bound11 : CostRow :=
  ⟨2,3,7,96,120,60,470588,932330,825692,
   25711008708143844408671393477458601640355247900524685364822016,
   6141809971312012544396690395182921323598494427450821806056288327098558085796059132042984307564500167325105112521442107271040788905,
   490196,962,2113473⟩

theorem bound11_valid : bound11.valid := by decide +kernel

theorem bound11_ready : bound11.ready :=
  ready8 (A:=61) (D:=1) (m:=21) (k:=39) bound11_valid (by decide +kernel)

theorem bound11_bound {n s2 s3 s7 : ℕ} (hn : 2^100000000 ≤ n)
    (h2 : s2 < 8) (h3 : s3 < 8) (h7 : s7 < 8)
    (d2 : top n 8 2 ∣ n-s2) (d3 : top n 8 3 ∣ n-s3) (d7 : top n 8 7 ∣ n-s7)
    (hap : s3+s7 = 2*s2) (hne : s3 ≠ s7) :
    let L := low 8 1000000 n
    min (L 2) 470588 + min (L 3) 932330 + min (L 7) 825692 < 2113473 :=
  by
    have ht := CostRow.sound (n:=n) (i:=s2) (j:=s3) (l:=s7) bound11_valid bound11_ready hn h2 h3 h7 d2 d3 d7 hap hne
    simp only [CostRow.value,bound11] at ht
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

end Erdos699.Peaks.Eight.Later
