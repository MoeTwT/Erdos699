module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (2, 7, 8)

The floor estimates use 326 rational frequencies and end at
228480. The coefficient bound applies at every index from 42016.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,9999996,65536⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨8,85,9999995,223437⟩,
    ⟨4,51,9999978,240676⟩,
    ⟨8,119,10000046,255250⟩,
    ⟨1,19,10000004,278392⟩,
    ⟨7,153,9999927,291637⟩,
    ⟨1,23,10000009,296456⟩,
    ⟨1,25,10000000,304339⟩,
    ⟨8,221,10000029,313779⟩,
    ⟨1,29,10000012,318372⟩,
    ⟨1,31,10000011,324678⟩,
    ⟨1,33,9999990,330589⟩,
    ⟨1,36,10000008,338816⟩,
    ⟨7,255,19999905,339935⟩,
    ⟨1,40,10000000,348777⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨4,187,10000012,363521⟩,
    ⟨8,391,9999825,367724⟩,
    ⟨1,51,9999978,371748⟩,
    ⟨1,53,9999987,375384⟩,
    ⟨1,55,9999990,378887⟩,
    ⟨1,59,10000028,385524⟩,
    ⟨7,425,9999825,388232⟩,
    ⟨8,493,10000012,389640⟩,
    ⟨1,65,9999990,394681⟩,
    ⟨8,527,9999825,395946⟩,
    ⟨1,67,10000018,397547⟩,
    ⟨1,70,19999980,401688⟩,
    ⟨2,153,9999927,410084⟩,
    ⟨8,629,9999842,412674⟩,
    ⟨4,323,10000080,415196⟩,
    ⟨1,84,10000032,418926⟩,
    ⟨1,85,9999995,420045⟩,
    ⟨1,89,10000040,424393⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨7,663,20000058,430277⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨8,799,10000284,435293⟩,
    ⟨1,101,10000010,436352⟩,
    ⟨1,104,10000016,439120⟩,
    ⟨4,425,9999825,441143⟩,
    ⟨1,109,9999987,443559⟩,
    ⟨1,110,9999990,444423⟩,
    ⟨8,901,10000199,446652⟩,
    ⟨4,459,9999774,448420⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨7,867,19999956,455641⟩,
    ⟨1,126,9999990,457263⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨8,1037,9999791,459944⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,135,9999990,463786⟩,
    ⟨1,138,10000032,465864⟩,
    ⟨7,969,20000160,466157⟩,
    ⟨1,140,10000060,467224⟩,
    ⟨1,143,9999990,469229⟩,
    ⟨4,595,19999735,472956⟩,
    ⟨8,1207,9999995,474297⟩,
    ⟨1,154,9999990,476236⟩,
    ⟨1,157,9999958,478060⟩,
    ⟨7,1105,20000500,478575⟩,
    ⟨1,160,10000000,479849⟩,
    ⟨1,167,9999960,483898⟩,
    ⟨8,1343,9999978,484392⟩,
    ⟨1,169,10000068,485024⟩,
    ⟨1,170,10000080,485581⟩,
    ⟨1,172,10000080,486687⟩,
    ⟨1,176,9999968,488861⟩,
    ⟨2,357,19999854,490194⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨4,731,10000080,492419⟩,
    ⟨1,186,9999918,494086⟩,
    ⟨1,190,10000080,496098⟩,
    ⟨1,191,9999996,496594⟩,
    ⟨1,193,9999909,497579⟩,
    ⟨1,196,9999920,499037⟩,
    ⟨7,1377,9999774,499381⟩,
    ⟨1,198,9999990,499997⟩,
    ⟨1,199,9999949,500473⟩,
    ⟨7,1445,20000245,503938⟩,
    ⟨1,219,9999978,509528⟩,
    ⟨1,225,9999900,512083⟩,
    ⟨1,228,10000080,513336⟩,
    ⟨1,231,29999970,514572⟩,
    ⟨1,234,9999990,515792⟩,
    ⟨1,237,9999978,516996⟩,
    ⟨1,268,29999920,528619⟩,
    ⟨1,272,10000080,530019⟩,
    ⟨1,279,9999918,532422⟩,
    ⟨1,291,9999924,536403⟩,
    ⟨1,307,20000129,541464⟩,
    ⟨1,311,9999894,542688⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,347,20000039,553044⟩,
    ⟨1,352,9999968,554397⟩,
    ⟨1,357,9999927,555730⟩,
    ⟨1,366,9999852,558084⟩,
    ⟨1,376,29999912,560633⟩,
    ⟨1,387,20000160,563359⟩,
    ⟨1,408,20000160,568356⟩,
    ⟨1,414,10000170,569736⟩,
    ⟨1,420,19999980,571096⟩,
    ⟨1,431,17627469,573541⟩,
    ⟨1,443,29999960,576137⟩,
    ⟨1,449,9999679,577409⟩,
    ⟨1,455,455,578664⟩,
    ⟨1,481,9999990,583918⟩,
    ⟨1,487,10000058,585090⟩,
    ⟨1,494,30000126,586440⟩,
    ⟨1,501,460920,587770⟩,
    ⟨1,521,20000148,591471⟩,
    ⟨1,536,5605488,594155⟩,
    ⟨1,573,29999988,600466⟩,
    ⟨1,597,20000097,604345⟩,
    ⟨1,605,40000180,605604⟩,
    ⟨1,639,3122793,610774⟩,
    ⟨1,648,56877552,612096⟩,
    ⟨1,657,10000197,613400⟩,
    ⟨1,722,29999822,622320⟩,
    ⟨1,742,70000280,624903⟩,
    ⟨1,783,20000169,629988⟩,
    ⟨1,805,20000225,632608⟩,
    ⟨1,816,40000320,633892⟩,
    ⟨1,827,26822091,635158⟩,
    ⟨1,861,7338303,638967⟩,
    ⟨1,873,5605533,640276⟩,
    ⟨1,960,23122560,649257⟩,
    ⟨1,973,16877658,650529⟩,
    ⟨1,987,10000284,651880⟩,
    ⟨1,1014,40460628,654432⟩,
    ⟨1,1028,29538552,655728⟩,
    ⟨1,1085,4394250,660830⟩,
    ⟨1,1100,45604900,662129⟩,
    ⟨1,1177,30000553,668526⟩,
    ⟨1,1209,69999891,671062⟩,
    ⟨1,1243,19999870,673684⟩,
    ⟨1,1260,19999980,674968⟩,
    ⟨1,1294,22373260,677486⟩,
    ⟨1,1312,14393952,678792⟩,
    ⟨1,1366,21088308,682606⟩,
    ⟨1,1385,9999700,683912⟩,
    ⟨1,1404,50000652,685200⟩,
    ⟨1,1423,9999421,686471⟩,
    ⟨1,1462,10000080,689027⟩,
    ⟨1,1523,10000018,692892⟩,
    ⟨1,1544,19999432,694187⟩,
    ⟨1,1565,25604965,695464⟩,
    ⟨1,1586,2483676,696724⟩,
    ⟨1,1675,1450550,701886⟩,
    ⟨1,1698,49999308,703176⟩,
    ⟨1,1744,12483552,705703⟩,
    ⟨1,1792,26306560,708270⟩,
    ⟨1,1842,38094402,710872⟩,
    ⟨1,1867,42022436,712147⟩,
    ⟨1,1892,461648,713404⟩,
    ⟨1,1998,49999950,718559⟩,
    ⟨1,2109,10000878,723671⟩,
    ⟨1,2138,26767760,724962⟩,
    ⟨1,2258,19538474,730125⟩,
    ⟨1,2320,97929520,732686⟩,
    ⟨1,2351,76416904,733941⟩,
    ⟨1,2384,29366112,735259⟩,
    ⟨1,2517,39539553,740392⟩,
    ⟨1,2551,32660453,741660⟩,
    ⟨1,2621,8549702,744220⟩,
    ⟨1,2693,8033219,746782⟩,
    ⟨1,2730,52435110,748072⟩]

private def neg : List Rated := [
    ⟨8,17,9999995,71267⟩,
    ⟨7,51,9999978,187765⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨7,85,9999995,236063⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,18,10000008,273280⟩,
    ⟨4,85,9999995,288973⟩,
    ⟨1,22,9999990,292253⟩,
    ⟨2,51,9999978,306212⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨1,28,10000004,315054⟩,
    ⟨7,221,10000029,326405⟩,
    ⟨1,32,10000000,327680⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨4,153,9999927,344548⟩,
    ⟨7,289,9999978,351769⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨7,323,10000080,362285⟩,
    ⟨1,49,10000018,367965⟩,
    ⟨8,425,9999825,375607⟩,
    ⟨4,221,10000029,379315⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨2,119,10000046,386322⟩,
    ⟨1,62,20000022,390214⟩,
    ⟨7,459,9999774,395509⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨8,595,19999735,407420⟩,
    ⟨7,527,9999825,408571⟩,
    ⟨1,77,9999990,410700⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨4,357,19999854,424658⟩,
    ⟨2,187,10000012,429057⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨7,697,9999859,435005⟩,
    ⟨1,100,10000000,435411⟩,
    ⟨8,833,10000165,439233⟩,
    ⟨1,106,10000040,440920⟩,
    ⟨7,765,20000160,443807⟩,
    ⟨7,799,10000284,447918⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨1,120,9999960,452649⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨4,493,10000012,455176⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨1,134,20000036,463083⟩,
    ⟨8,1105,20000500,465949⟩,
    ⟨4,561,20000211,467393⟩,
    ⟨7,1003,9999910,469418⟩,
    ⟨1,145,10000070,470542⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨7,1037,9999791,472569⟩,
    ⟨1,153,9999927,475620⟩,
    ⟨4,629,9999842,478210⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,161,10000032,480438⟩,
    ⟨2,323,10000080,480732⟩,
    ⟨1,164,10000064,482184⟩,
    ⟨1,165,9999990,482759⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨1,168,10000032,484462⟩,
    ⟨1,171,10000080,486136⟩,
    ⟨1,175,10000025,488322⟩,
    ⟨7,1241,9999978,489549⟩,
    ⟨1,178,10000040,489929⟩,
    ⟨1,180,10000080,490986⟩,
    ⟨7,1275,19999650,492105⟩,
    ⟨8,1547,19999616,497762⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨2,391,9999825,498796⟩,
    ⟨1,200,10000000,500947⟩,
    ⟨7,1411,9999757,501687⟩,
    ⟨1,202,20000020,501888⟩,
    ⟨1,203,9999983,502355⟩,
    ⟨1,205,9999900,503282⟩,
    ⟨1,209,10000023,505109⟩,
    ⟨1,216,30000024,508224⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,247,10000042,520904⟩,
    ⟨1,251,10460927,522423⟩,
    ⟨1,254,29538930,523546⟩,
    ⟨1,261,9999954,526116⟩,
    ⟨1,264,10000056,527197⟩,
    ⟨1,275,19999925,531057⟩,
    ⟨1,303,20000121,540224⟩,
    ⟨1,320,3122560,545385⟩,
    ⟨1,324,26877420,546560⟩,
    ⟨1,338,10000068,550560⟩,
    ⟨1,361,20000122,556784⟩,
    ⟨1,371,30000173,559367⟩,
    ⟨1,392,49999992,564573⟩,
    ⟨1,397,10000033,565771⟩,
    ⟨1,403,10000042,567190⟩,
    ⟨1,425,20000075,572215⟩,
    ⟨1,437,17627269,574848⟩,
    ⟨1,461,40000048,579903⟩,
    ⟨1,468,30000204,581328⟩,
    ⟨1,507,460863,588896⟩,
    ⟨1,514,20000254,590192⟩,
    ⟨1,550,15605150,596593⟩,
    ⟨1,558,9999918,597958⟩,
    ⟨1,566,30000264,599304⟩,
    ⟨1,589,10000042,603070⟩,
    ⟨1,614,10000218,607000⟩,
    ⟨1,622,19999788,608224⟩,
    ⟨1,630,39999960,609432⟩,
    ⟨1,675,20000250,615956⟩,
    ⟨1,693,39999960,618444⟩,
    ⟨1,703,10000175,619798⟩,
    ⟨1,712,30000120,621001⟩,
    ⟨1,752,29539312,626169⟩,
    ⟨1,762,20461224,627418⟩,
    ⟨1,773,39999658,628773⟩,
    ⟨1,838,19538808,636407⟩,
    ⟨1,850,19999650,637751⟩,
    ⟨1,885,10159800,641566⟩,
    ⟨1,897,20067684,642840⟩,
    ⟨1,909,10000818,644096⟩,
    ⟨1,934,10000338,646661⟩,
    ⟨1,947,19999693,647968⟩,
    ⟨1,1000,30000000,653117⟩,
    ⟨1,1042,40000296,657007⟩,
    ⟨1,1115,26877075,663409⟩,
    ⟨1,1130,3123320,664673⟩,
    ⟨1,1145,30000145,665919⟩,
    ⟨1,1161,39999933,667231⟩,
    ⟨1,1193,70000468,669802⟩,
    ⟨1,1226,10000482,672382⟩,
    ⟨1,1330,66367000,680080⟩,
    ⟨1,1348,31487932,681351⟩,
    ⟨1,1443,9999990,687790⟩,
    ⟨1,1482,49999716,690312⟩,
    ⟨1,1503,9999459,691642⟩,
    ⟨1,1608,5605488,698027⟩,
    ⟨1,1630,23933290,699312⟩,
    ⟨1,1652,47283544,700579⟩,
    ⟨1,1721,24966547,704448⟩,
    ⟨1,1768,19840496,706995⟩,
    ⟨1,1817,24792965,709580⟩,
    ⟨1,1918,25605300,714695⟩,
    ⟨1,1945,36877200,716017⟩,
    ⟨1,1971,14106447,717272⟩,
    ⟨1,2025,17180100,719828⟩,
    ⟨1,2081,4788381,722407⟩,
    ⟨1,2168,50460200,726279⟩,
    ⟨1,2197,16306134,727536⟩,
    ⟨1,2227,20000687,728818⟩,
    ⟨1,2288,5095376,731373⟩,
    ⟨1,2416,152372288,736520⟩,
    ⟨1,2449,20172413,737802⟩,
    ⟨1,2483,9999041,739106⟩,
    ⟨1,2586,70000434,742949⟩]

private def tail : List Tail := ⟨7140,2800703180⟩ :: [
    ⟨2,23⟩,
    ⟨14,130⟩,
    ⟨75,2034⟩,
    ⟨2100,13925596⟩,
    ⟨2477,32434597⟩,
    ⟨3021,12483800⟩,
    ⟨5398,11451369⟩]

private def early : List Tail := [
    ⟨2,23⟩,
    ⟨14,130⟩,
    ⟨75,2034⟩,
    ⟨2100,13925596⟩,
    ⟨2477,32434597⟩,
    ⟨3021,12483800⟩,
    ⟨5398,11451369⟩]
private def late : List Tail := [
    ⟨7152,39996486⟩,
    ⟨7292,22373897⟩,
    ⟨7343,43294932⟩,
    ⟨11279,27394536⟩,
    ⟨11771,92386186⟩,
    ⟨14139,29538308⟩,
    ⟨14279,90210095⟩,
    ⟨30684,35858398⟩,
    ⟨57940,129380664⟩,
    ⟨115583,39794622⟩,
    ⟨141899,32346748⟩,
    ⟨219283,33567349⟩,
    ⟨228480,2114263410⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨17,8⟩,
    ⟨17,7⟩]

private theorem posPiece0 : Sharp.ratedOK 119 42016 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 119 42016 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 119 42016 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 119 42016 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 119 42016 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 119 42016 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 119 10000000 2489 42016 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 14 49 56 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 22635517 2871459899 2730 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 14 49 56 10000000 37 1 1 0 7141 2871459899 25 2730 = true := by
  decide +kernel

private theorem win17_8_0 :
    Fast6.window (raw pos) (raw neg) tail 14 49 56 10000000 42 17 8 0 3361 2871459899 27 2730 = true := by
  decide +kernel

private theorem win17_7_0 :
    Fast6.window (raw pos) (raw neg) tail 14 49 56 10000000 41 17 7 0 2941 2871459899 26 2730 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 14 49 56 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win17_8_0)
      (Packed.cons (Fast6.window_sound rates win17_7_0)
      Packed.nil)))

private theorem posRate0 :
    Bands.exactRates ((raw pos).take 0) = true := by
  decide +kernel

private theorem negRate0 :
    Bands.exactRates ((raw neg).take 0) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 0 0)
      (Bands.reduced (raw neg) (raw pos) 0 0) 22635517 2871459899 2730 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 0 0)
      (Bands.reduced (raw neg) (raw pos) 0 0) (early ++ late)
      (((raw neg).take 0).map Term.w).sum 39 1 7140 14280 22635517 2871459899 26 2730 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7140 14280 :=
  (Bands.prune (j:=0) (k:=0) (s:=7140) (t:=14280) (u:=1)
      (by decide) (l:=7140) (h:=14280) rfl rfl posRate0 negRate0
      (Fast6.endpoints rates0 band0_0))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 17929637 2861754021 2730 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 39 3 4760 9520 17929637 2861754021 25 2730 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 14280 28560 :=
  (Bands.prune (j:=1) (k:=1) (s:=4760) (t:=9520) (u:=3)
      (by decide) (l:=14280) (h:=28560) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 17929637 2861754021 2730 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 40 6 4760 9520 17929637 2861754021 25 2730 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 28560 57120 :=
  (Bands.prune (j:=1) (k:=1) (s:=4760) (t:=9520) (u:=6)
      (by decide) (l:=28560) (h:=57120) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates2 band2_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate3 :
    Bands.exactRates ((raw neg).take 3) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) 16206948 2851459906 2730 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 41 10 5712 11424 16206948 2851459906 25 2730 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 57120 114240 :=
  (Bands.prune (j:=2) (k:=3) (s:=5712) (t:=11424) (u:=10)
      (by decide) (l:=57120) (h:=114240) rfl rfl posRate2 negRate3
      (Fast6.endpoints rates3 band3_0))

private theorem posRate5 :
    Bands.exactRates ((raw pos).take 5) = true := by
  decide +kernel

private theorem negRate5 :
    Bands.exactRates ((raw neg).take 5) = true := by
  decide +kernel

private theorem rates4 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 5 5)
      (Bands.reduced (raw neg) (raw pos) 5 5) 14019276 2821669975 2730 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 5 5)
      (Bands.reduced (raw neg) (raw pos) 5 5) (early ++ late)
      (((raw neg).take 5).map Term.w).sum 43 17 6720 13440 14019276 2821669975 26 2730 = true := by
  decide +kernel

private theorem segment4 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 114240 228480 :=
  (Bands.prune (j:=5) (k:=5) (s:=6720) (t:=13440) (u:=17)
      (by decide) (l:=114240) (h:=228480) rfl rfl posRate5 negRate5
      (Fast6.endpoints rates4 band4_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7140 228480 :=
  (Bands.join
      (Bands.join
      segment0
      segment1)
      (Bands.join
      segment2
      (Bands.join
      segment3
      segment4)))

theorem f2_7_8 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (14*k) (49*k+s) (56*k) (2489^k) A B D := by
  refine Sharp.common_of_sweep (x:=14) (y:=49) (z:=56) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f2_8_7 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (14*k) (56*k+s) (49*k) (2489^k) A B D := by
  refine Sharp.common_of_sweep (x:=14) (y:=56) (z:=49) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (14*k) (56*k) (49*k) q = doubleCarry (14*k) (49*k) (56*k) q := by
    unfold doubleCarry
    rw [show 14*k + 56*k + 49*k = 14*k + 49*k + 56*k by ac_rfl,
      show 14*k/q + 56*k/q + 49*k/q = 14*k/q + 49*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_2_8 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (49*k) (14*k+s) (56*k) (2489^k) A B D := by
  refine Sharp.common_of_sweep (x:=49) (y:=14) (z:=56) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (49*k) (14*k) (56*k) q = doubleCarry (14*k) (49*k) (56*k) q := by
    unfold doubleCarry
    rw [show 49*k + 14*k + 56*k = 14*k + 49*k + 56*k by ac_rfl,
      show 49*k/q + 14*k/q + 56*k/q = 14*k/q + 49*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_8_2 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (49*k) (56*k+s) (14*k) (2489^k) A B D := by
  refine Sharp.common_of_sweep (x:=49) (y:=56) (z:=14) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (49*k) (56*k) (14*k) q = doubleCarry (14*k) (49*k) (56*k) q := by
    unfold doubleCarry
    rw [show 49*k + 56*k + 14*k = 14*k + 49*k + 56*k by ac_rfl,
      show 49*k/q + 56*k/q + 14*k/q = 14*k/q + 49*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f8_2_7 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (56*k) (14*k+s) (49*k) (2489^k) A B D := by
  refine Sharp.common_of_sweep (x:=56) (y:=14) (z:=49) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (56*k) (14*k) (49*k) q = doubleCarry (14*k) (49*k) (56*k) q := by
    unfold doubleCarry
    rw [show 56*k + 14*k + 49*k = 14*k + 49*k + 56*k by ac_rfl,
      show 56*k/q + 14*k/q + 49*k/q = 14*k/q + 49*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f8_7_2 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (56*k) (49*k+s) (14*k) (2489^k) A B D := by
  refine Sharp.common_of_sweep (x:=56) (y:=49) (z:=14) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (56*k) (49*k) (14*k) q = doubleCarry (14*k) (49*k) (56*k) q := by
    unfold doubleCarry
    rw [show 56*k + 49*k + 14*k = 14*k + 49*k + 56*k by ac_rfl,
      show 56*k/q + 49*k/q + 14*k/q = 14*k/q + 49*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
