module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (7, 9, 9)

The floor estimates use 238 rational frequencies and end at
48000. The coefficient bound applies at every index from 40000.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,9999974,65536⟩,
    ⟨1,5,10000000,152169⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨1,8,10000000,196607⟩,
    ⟨1,11,10000001,226717⟩,
    ⟨1,12,9999996,234944⟩,
    ⟨1,13,10000003,242512⟩,
    ⟨7,100,10000000,251428⟩,
    ⟨1,19,10000004,278392⟩,
    ⟨7,150,10000050,289765⟩,
    ⟨1,27,9999990,311616⟩,
    ⟨1,28,10000004,315054⟩,
    ⟨1,30,20000010,321577⟩,
    ⟨1,36,10000008,338816⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨1,50,10000000,369875⟩,
    ⟨1,52,19999980,373584⟩,
    ⟨7,375,10000125,376398⟩,
    ⟨1,61,9999974,388676⟩,
    ⟨7,450,9999900,393637⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨1,68,10000012,398947⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨1,70,9999990,401688⟩,
    ⟨1,71,9999995,403029⟩,
    ⟨1,75,20000025,408211⟩,
    ⟨1,78,19999980,411920⟩,
    ⟨7,550,10000100,412610⟩,
    ⟨1,80,10000000,414313⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨7,650,19999850,428404⟩,
    ⟨1,96,10000032,431552⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨1,102,19999956,437284⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨1,107,10000006,441808⟩,
    ⟨1,110,9999990,444423⟩,
    ⟨1,111,9999990,445278⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨7,800,10000000,448036⟩,
    ⟨1,116,10000012,449444⟩,
    ⟨7,825,9999825,450946⟩,
    ⟨7,850,10000250,453768⟩,
    ⟨1,124,19999960,455750⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨1,130,29999970,460217⟩,
    ⟨7,975,20000175,466741⟩,
    ⟨7,1000,10000000,469134⟩,
    ⟨1,144,9999936,469888⟩,
    ⟨1,164,19999964,482184⟩,
    ⟨1,167,9999960,483898⟩,
    ⟨1,173,11372674,487235⟩,
    ⟨1,176,8627344,488861⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨1,192,9999936,497088⟩,
    ⟨1,196,13745480,499037⟩,
    ⟨1,199,6254570,500473⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,238,39999946,517394⟩,
    ⟨1,255,10000080,523917⟩,
    ⟨1,265,10000040,527554⟩,
    ⟨1,269,15525604,528971⟩,
    ⟨1,284,30483140,534101⟩,
    ⟨1,289,5236102,535751⟩,
    ⟨1,310,23421120,542384⟩,
    ⟨1,316,10034580,544196⟩,
    ⟨1,339,15077703,550839⟩,
    ⟨1,364,9717344,557566⟩,
    ⟨1,384,245376,562624⟩,
    ⟨1,397,3745695,565771⟩,
    ⟨1,405,20000115,567658⟩,
    ⟨1,419,9999854,570871⟩,
    ⟨1,427,19999826,572659⟩,
    ⟨1,434,29999816,574197⟩,
    ⟨1,442,6721052,575923⟩,
    ⟨1,458,17278050,579286⟩,
    ⟨1,466,3420906,580923⟩,
    ⟨1,474,13991532,582532⟩,
    ⟨1,491,14102993,585864⟩,
    ⟨1,500,12373000,587581⟩,
    ⟨1,518,15077944,590925⟩,
    ⟨1,527,10127359,592554⟩,
    ⟨1,576,24763968,600960⟩,
    ⟨1,587,1974081,602748⟩,
    ⟨1,597,3745578,604345⟩,
    ⟨1,608,39999712,606072⟩,
    ⟨1,630,13386240,609432⟩,
    ⟨1,641,10000241,611069⟩,
    ⟨1,652,11740564,612678⟩,
    ⟨1,664,1056424,614402⟩,
    ⟨1,712,4477768,621001⟩,
    ⟨1,725,50000350,622712⟩,
    ⟨1,765,21359565,627790⟩,
    ⟨1,778,17683940,629383⟩,
    ⟨1,821,9999780,634469⟩,
    ⟨1,850,29517100,637751⟩,
    ⟨1,929,9999756,646154⟩,
    ⟨1,946,1051952,647868⟩,
    ⟨1,962,4922554,649454⟩,
    ⟨1,997,11372779,652833⟩,
    ⟨1,1015,18838400,654525⟩,
    ⟨1,1033,2533949,656187⟩,
    ⟨1,1051,5112064,657820⟩,
    ⟨1,1070,32857560,659514⟩,
    ⟨1,1109,36974060,662899⟩,
    ⟨1,1169,18934293,667881⟩,
    ⟨1,1233,23373981,672920⟩,
    ⟨1,1323,8729154,679581⟩,
    ⟨1,1371,11013243,682951⟩,
    ⟨1,1395,9999360,684592⟩,
    ⟨1,1446,20773236,687987⟩,
    ⟨1,1471,12071026,689607⟩,
    ⟨1,1498,10000648,691327⟩,
    ⟨1,1524,24280368,692954⟩,
    ⟨1,1608,37397256,698027⟩,
    ⟨1,1636,10035224,699659⟩,
    ⟨1,1665,9999990,701320⟩,
    ⟨1,1695,7151205,703009⟩,
    ⟨1,1725,5397525,704668⟩,
    ⟨1,1756,37857604,706352⟩,
    ⟨1,1788,7101936,708059⟩,
    ⟨1,1852,39999496,711384⟩]

private def neg : List Rated := [
    ⟨9,25,10000000,96595⟩,
    ⟨1,4,10000000,131072⟩,
    ⟨1,6,10000002,169408⟩,
    ⟨7,50,10000000,185892⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨7,75,9999975,224229⟩,
    ⟨1,14,19999994,249518⟩,
    ⟨1,15,10000005,256041⟩,
    ⟨1,22,9999990,292253⟩,
    ⟨1,25,10000000,304339⟩,
    ⟨1,26,20000006,308048⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨1,40,10000000,348777⟩,
    ⟨7,325,9999925,362868⟩,
    ⟨1,48,9999984,366016⟩,
    ⟨1,54,9999990,377152⟩,
    ⟨1,55,9999990,378887⟩,
    ⟨1,56,9999976,380590⟩,
    ⟨7,400,10000000,382500⟩,
    ⟨7,425,9999825,388232⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨1,64,10000000,393215⟩,
    ⟨1,65,19999980,394681⟩,
    ⟨7,500,10000000,403598⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨1,77,9999990,410700⟩,
    ⟨1,81,10000017,415488⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨7,575,9999825,416813⟩,
    ⟨1,84,10000032,418926⟩,
    ⟨7,600,10000200,420837⟩,
    ⟨1,88,9999968,423325⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨1,91,9999990,426494⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨1,95,19999970,430562⟩,
    ⟨1,104,20000032,439120⟩,
    ⟨1,106,10000040,440920⟩,
    ⟨7,750,9999750,441934⟩,
    ⟨7,775,9999825,445035⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨1,120,9999960,452649⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨1,123,10000023,454984⟩,
    ⟨7,900,9999900,459173⟩,
    ⟨1,132,10000056,461661⟩,
    ⟨7,925,10000175,461763⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨1,134,10000018,463083⟩,
    ⟨1,142,19999990,468565⟩,
    ⟨1,143,19999980,469229⟩,
    ⟨1,145,19999995,470542⟩,
    ⟨1,150,10000050,473747⟩,
    ⟨1,153,6579000,475620⟩,
    ⟨1,156,13420992,477456⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,203,29999949,502355⟩,
    ⟨1,207,9999963,504200⟩,
    ⟨1,210,19999980,505560⟩,
    ⟨1,214,10000006,507344⟩,
    ⟨1,218,10000096,509095⟩,
    ⟨1,226,10000048,512503⟩,
    ⟨1,234,19999980,515792⟩,
    ⟨1,247,6475846,520904⟩,
    ⟨1,251,23523971,522423⟩,
    ⟨1,260,10000120,525753⟩,
    ⟨1,274,5525758,530712⟩,
    ⟨1,294,5719476,537373⟩,
    ⟨1,305,13420915,540846⟩,
    ⟨1,327,10034649,547431⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,345,16450635,552498⟩,
    ⟨1,351,3866967,554128⟩,
    ⟨1,357,24477705,555730⟩,
    ⟨1,370,29999970,559112⟩,
    ⟨1,390,23990850,564089⟩,
    ⟨1,450,12416400,577619⟩,
    ⟨1,483,38995005,584311⟩,
    ⟨1,509,22926378,589268⟩,
    ⟨1,537,34280469,594331⟩,
    ⟨1,546,13781040,595902⟩,
    ⟨1,556,20693208,597618⟩,
    ⟨1,566,30483062,599304⟩,
    ⟨1,618,13421106,607614⟩,
    ⟨1,676,1654172,616096⟩,
    ⟨1,688,31108608,617759⟩,
    ⟨1,700,14760200,619394⟩,
    ⟨1,738,1177110,624392⟩,
    ⟨1,751,7583598,626043⟩,
    ⟨1,806,5525936,632726⟩,
    ⟨1,835,44474605,636068⟩,
    ⟨1,866,45768966,639514⟩,
    ⟨1,881,20468273,641138⟩,
    ⟨1,897,7583238,642840⟩,
    ⟨1,913,20699536,644511⟩,
    ⟨1,980,22343020,651207⟩,
    ⟨1,1089,10000287,661178⟩,
    ⟨1,1190,23456090,669564⟩,
    ⟨1,1211,15521387,671218⟩,
    ⟨1,1255,19647025,674592⟩,
    ⟨1,1277,20000374,676236⟩,
    ⟨1,1300,8213400,677923⟩,
    ⟨1,1347,17449038,681281⟩,
    ⟨1,1420,20483500,686271⟩,
    ⟨1,1552,65303504,694675⟩,
    ⟨1,1579,8932403,696306⟩,
    ⟨1,1819,38921143,709684⟩,
    ⟨1,1885,47715005,713054⟩]

private def tail : List Tail := ⟨6000,1679273377⟩ :: [
    ⟨121,887⟩,
    ⟨1345,5523999⟩,
    ⟨1356,13560490⟩,
    ⟨2171,42214375⟩,
    ⟨6000,92406260⟩]

private def early : List Tail := [
    ⟨121,887⟩,
    ⟨1345,5523999⟩,
    ⟨1356,13560490⟩,
    ⟨2171,42214375⟩,
    ⟨6000,92406260⟩]
private def late : List Tail := [
    ⟨6238,37310000⟩,
    ⟨7390,54942732⟩,
    ⟨10558,17879352⟩,
    ⟨11698,16450434⟩,
    ⟨12345,17979979⟩,
    ⟨19595,58947819⟩,
    ⟨24744,20407606⟩,
    ⟨29944,53098805⟩,
    ⟨48000,1248550639⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨25,9⟩,
    ⟨25,7⟩]

private theorem posFinal : Sharp.ratedOK 125 40000 pos := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 125 40000 pos :=
  posFinal

private theorem negFinal : Sharp.ratedOK 125 40000 neg := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 125 40000 neg :=
  negFinal

private theorem upper : Sharp.budget pos neg (early ++ late) 125 10000000 2281285334 40000 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 35 45 45 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 23624290 1734063152 1885 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 35 45 45 10000000 36 1 1 0 6001 1734063152 24 1885 = true := by
  decide +kernel

private theorem win25_9_0 :
    Fast6.window (raw pos) (raw neg) tail 35 45 45 10000000 41 25 9 0 2161 1734063152 26 1885 = true := by
  decide +kernel

private theorem win25_7_0 :
    Fast6.window (raw pos) (raw neg) tail 35 45 45 10000000 40 25 7 0 1681 1734063152 25 1885 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 35 45 45 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win25_9_0)
      (Packed.cons (Fast6.window_sound rates win25_7_0)
      Packed.nil)))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate0 :
    Bands.exactRates ((raw neg).take 0) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) 23624290 1729063165 1885 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) (early ++ late)
      (((raw neg).take 0).map Term.w).sum 37 2 3000 6000 23624290 1729063165 24 1885 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6000 12000 :=
  (Bands.prune (j:=1) (k:=0) (s:=3000) (t:=6000) (u:=2)
      (by decide) (l:=6000) (h:=12000) rfl rfl posRate1 negRate0
      (Fast6.endpoints rates0 band0_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate2 :
    Bands.exactRates ((raw neg).take 2) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) 17524290 1714963165 1885 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) (early ++ late)
      (((raw neg).take 2).map Term.w).sum 38 5 2400 4800 17524290 1714963165 24 1885 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 12000 24000 :=
  (Bands.prune (j:=2) (k:=2) (s:=2400) (t:=4800) (u:=5)
      (by decide) (l:=12000) (h:=24000) rfl rfl posRate2 negRate2
      (Fast6.endpoints rates1 band1_0))

private theorem posRate4 :
    Bands.exactRates ((raw pos).take 4) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 4 4)
      (Bands.reduced (raw neg) (raw pos) 4 4) 14457623 1694575072 1885 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 4 4)
      (Bands.reduced (raw neg) (raw pos) 4 4) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 39 8 3000 6000 14457623 1694575072 24 1885 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 24000 48000 :=
  (Bands.prune (j:=4) (k:=4) (s:=3000) (t:=6000) (u:=8)
      (by decide) (l:=24000) (h:=48000) rfl rfl posRate4 negRate4
      (Fast6.endpoints rates2 band2_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6000 48000 :=
  (Bands.join
      segment0
      (Bands.join
      segment1
      segment2))

theorem f7_9_9 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (35*k) (45*k+s) (45*k) (2281285334^k) A B D := by
  refine Sharp.common_of_sweep (x:=35) (y:=45) (z:=45) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f9_7_9 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (45*k) (35*k+s) (45*k) (2281285334^k) A B D := by
  refine Sharp.common_of_sweep (x:=45) (y:=35) (z:=45) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (45*k) (35*k) (45*k) q = doubleCarry (35*k) (45*k) (45*k) q := by
    unfold doubleCarry
    rw [show 45*k + 35*k + 45*k = 35*k + 45*k + 45*k by ac_rfl,
      show 45*k/q + 35*k/q + 45*k/q = 35*k/q + 45*k/q + 45*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f9_9_7 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (45*k) (45*k+s) (35*k) (2281285334^k) A B D := by
  refine Sharp.common_of_sweep (x:=45) (y:=45) (z:=35) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (45*k) (45*k) (35*k) q = doubleCarry (35*k) (45*k) (45*k) q := by
    unfold doubleCarry
    rw [show 45*k + 45*k + 35*k = 35*k + 45*k + 45*k by ac_rfl,
      show 45*k/q + 45*k/q + 35*k/q = 35*k/q + 45*k/q + 45*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
