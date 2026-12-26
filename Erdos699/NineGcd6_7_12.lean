module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (6, 7, 12)

The floor estimates use 322 rational frequencies and end at
120000. The coefficient bound applies at every index from 40000.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,10000000,65536⟩,
    ⟨1,3,9999999,103872⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨7,75,9999975,224229⟩,
    ⟨12,175,10000025,253378⟩,
    ⟨7,125,10000000,272526⟩,
    ⟨4,75,9999975,277139⟩,
    ⟨12,275,10000100,296112⟩,
    ⟨1,25,10000000,304339⟩,
    ⟨1,27,9999990,311616⟩,
    ⟨1,29,10000012,318372⟩,
    ⟨1,31,10000011,324678⟩,
    ⟨1,37,9999990,341406⟩,
    ⟨12,475,10000175,347787⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨1,45,19999980,359914⟩,
    ⟨7,325,9999925,362868⟩,
    ⟨12,575,9999825,365851⟩,
    ⟨1,52,10000016,373584⟩,
    ⟨1,53,9999987,375384⟩,
    ⟨1,60,10000020,387113⟩,
    ⟨7,425,9999825,388232⟩,
    ⟨1,63,9999990,391727⟩,
    ⟨12,775,9999825,394073⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨7,475,10000175,398749⟩,
    ⟨1,78,9999990,411920⟩,
    ⟨1,79,9999978,413124⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨1,85,9999995,420045⟩,
    ⟨1,89,10000040,424393⟩,
    ⟨12,1075,9999650,425011⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨7,675,10000125,431973⟩,
    ⟨12,1175,10000425,433421⟩,
    ⟨1,99,9999990,434461⟩,
    ⟨1,102,19999956,437284⟩,
    ⟨1,103,9999961,438206⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨1,107,10000006,441808⟩,
    ⟨1,110,9999990,444423⟩,
    ⟨7,775,9999825,445035⟩,
    ⟨2,225,9999900,446547⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨1,120,9999960,452649⟩,
    ⟨12,1475,10000500,454920⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,137,10000041,465176⟩,
    ⟨1,138,10000032,465864⟩,
    ⟨1,139,9999938,466546⟩,
    ⟨12,1675,9999750,466942⟩,
    ⟨1,144,9999936,469888⟩,
    ⟨7,1025,9999900,471469⟩,
    ⟨12,1775,10000350,472425⟩,
    ⟨1,149,9999986,473115⟩,
    ⟨1,150,10000050,473747⟩,
    ⟨1,152,9999928,475000⟩,
    ⟨1,153,20000007,475620⟩,
    ⟨1,154,9999990,476236⟩,
    ⟨1,157,9999958,478060⟩,
    ⟨1,160,10000000,479849⟩,
    ⟨7,1125,20000250,480271⟩,
    ⟨12,1975,9999425,482520⟩,
    ⟨7,1175,10000425,484382⟩,
    ⟨4,675,10000125,484884⟩,
    ⟨12,2075,9999425,487190⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨1,186,9999918,494086⟩,
    ⟨1,187,10000012,494593⟩,
    ⟨1,191,9999996,496594⟩,
    ⟨1,195,9999990,498553⟩,
    ⟨1,199,9999949,500473⟩,
    ⟨1,200,10000000,500947⟩,
    ⟨6,1225,9999675,502897⟩,
    ⟨1,207,19999926,504200⟩,
    ⟨1,210,9999990,505560⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,228,10000080,513336⟩,
    ⟨1,234,9999990,515792⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,264,10000056,527197⟩,
    ⟨1,268,20000036,528619⟩,
    ⟨1,272,6673248,530019⟩,
    ⟨1,279,9999918,532422⟩,
    ⟨1,283,14170659,533768⟩,
    ⟨1,287,2601942,535095⟩,
    ⟨1,320,10000000,545385⟩,
    ⟨1,347,9999846,553044⟩,
    ⟨1,352,19999936,554397⟩,
    ⟨1,357,19999854,555730⟩,
    ⟨1,366,9999852,558084⟩,
    ⟨1,376,40000008,560633⟩,
    ⟨1,387,10000080,563359⟩,
    ⟨1,403,20000084,567190⟩,
    ⟨1,425,9999825,572215⟩,
    ⟨1,437,9999871,574848⟩,
    ⟨1,443,9999839,576137⟩,
    ⟨1,468,6673212,581328⟩,
    ⟨1,481,9999990,583918⟩,
    ⟨1,487,30000174,585090⟩,
    ⟨1,521,10000074,591471⟩,
    ⟨1,528,4825920,592733⟩,
    ⟨1,550,6673150,596593⟩,
    ⟨1,558,9999918,597958⟩,
    ⟨1,566,15829322,599304⟩,
    ⟨1,605,26673240,605604⟩,
    ⟨1,614,50099330,607000⟩,
    ⟨1,639,29999772,610774⟩,
    ⟨1,648,19999872,612096⟩,
    ⟨1,657,9025866,613400⟩,
    ⟨1,666,19999980,614686⟩,
    ⟨1,703,5829276,619798⟩,
    ⟨1,722,6077796,622320⟩,
    ⟨1,742,29999802,624903⟩,
    ⟨1,816,23938992,633892⟩,
    ⟨1,827,36061335,635158⟩,
    ⟨1,861,27397881,638967⟩,
    ⟨1,873,20258838,640276⟩,
    ⟨1,897,16673436,642840⟩,
    ⟨1,909,30099717,644096⟩,
    ⟨1,922,10000012,645439⟩,
    ⟨1,934,3326908,646661⟩,
    ⟨1,947,6673509,647968⟩,
    ⟨1,973,3102897,650529⟩,
    ⟨1,987,29999865,651880⟩,
    ⟨1,1000,13228000,653117⟩,
    ⟨1,1014,10000068,654432⟩,
    ⟨1,1085,39999610,660830⟩,
    ⟨1,1115,30000190,663409⟩,
    ⟨1,1177,36676497,668526⟩,
    ⟨1,1193,11612662,669802⟩,
    ⟨1,1243,53327186,673684⟩,
    ⟨1,1277,30000561,676236⟩,
    ⟨1,1366,36107478,682606⟩,
    ⟨1,1404,3327480,685200⟩,
    ⟨1,1423,24071468,686471⟩,
    ⟨1,1462,3922546,689027⟩,
    ⟨1,1503,6772518,691642⟩,
    ⟨1,1523,10000018,692892⟩,
    ⟨1,1544,19999432,694187⟩,
    ⟨1,1565,35829110,695464⟩,
    ⟨1,1721,62592770,704448⟩,
    ⟨1,1744,1356832,705703⟩,
    ⟨1,1892,54544468,713404⟩,
    ⟨1,1971,16804746,717272⟩,
    ⟨1,2025,22546350,719828⟩,
    ⟨1,2053,22780088,721126⟩,
    ⟨1,2081,43003865,722407⟩,
    ⟨1,2138,3425076,724962⟩,
    ⟨1,2197,36665733,727536⟩,
    ⟨1,2258,19999106,730125⟩,
    ⟨1,2288,68996928,731373⟩,
    ⟨1,2320,25888880,732686⟩,
    ⟨1,2384,42859552,735259⟩,
    ⟨1,2517,75927822,740392⟩,
    ⟨1,2657,10258677,745510⟩,
    ⟨1,2693,18603244,746782⟩]

private def neg : List Rated := [
    ⟨12,25,10000000,69395⟩,
    ⟨7,25,10000000,120356⟩,
    ⟨1,6,10000002,169408⟩,
    ⟨1,9,9999999,207744⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,15,10000005,256041⟩,
    ⟨1,21,20000001,287854⟩,
    ⟨1,22,9999990,292253⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨6,175,10000025,318914⟩,
    ⟨7,225,9999900,328101⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨2,75,9999975,342675⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨1,40,10000000,348777⟩,
    ⟨6,275,10000100,361648⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨1,48,9999984,366016⟩,
    ⟨1,50,10000000,369875⟩,
    ⟨1,51,9999978,371748⟩,
    ⟨7,375,19999875,376398⟩,
    ⟨4,225,9999900,381011⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨1,74,9999990,406942⟩,
    ⟨1,75,9999975,408211⟩,
    ⟨6,475,10000175,413323⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨1,87,10000041,422244⟩,
    ⟨7,625,10000000,424696⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨1,93,20000022,428550⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨6,575,9999825,431387⟩,
    ⟨1,98,10000018,433501⟩,
    ⟨12,1225,9999675,437361⟩,
    ⟨1,106,10000040,440920⟩,
    ⟨1,111,19999980,445278⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨1,123,20000046,454984⟩,
    ⟨1,125,10000000,456509⟩,
    ⟨6,775,9999825,459609⟩,
    ⟨4,525,19999875,461122⟩,
    ⟨1,134,10000018,463083⟩,
    ⟨1,135,9999990,463786⟩,
    ⟨7,975,20000175,466741⟩,
    ⟨1,140,10000060,467224⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨1,148,10000064,472478⟩,
    ⟨1,155,9999980,476848⟩,
    ⟨1,156,10000068,477456⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,159,19999974,479257⟩,
    ⟨12,1925,20000750,480095⟩,
    ⟨1,161,10000032,480438⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨1,175,10000025,488322⟩,
    ⟨1,178,10000040,489929⟩,
    ⟨6,1075,9999650,490547⟩,
    ⟨1,180,10000080,490986⟩,
    ⟨7,1275,19999650,492105⟩,
    ⟨1,190,10000080,496098⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨6,1175,10000425,498957⟩,
    ⟨1,198,9999990,499997⟩,
    ⟨1,201,9999951,501419⟩,
    ⟨1,203,9999983,502355⟩,
    ⟨7,1425,19999875,502621⟩,
    ⟨1,205,9999900,503282⟩,
    ⟨1,206,10000064,503742⟩,
    ⟨4,825,19999650,503857⟩,
    ⟨1,213,9999924,506901⟩,
    ⟨1,216,9999936,508224⟩,
    ⟨1,219,9999978,509528⟩,
    ⟨1,247,10000042,520904⟩,
    ⟨1,275,16673250,531057⟩,
    ⟨1,291,9999924,536403⟩,
    ⟨1,299,6673381,538968⟩,
    ⟨1,303,20099505,540224⟩,
    ⟨1,307,9999911,541464⟩,
    ⟨1,311,9999894,542688⟩,
    ⟨1,324,9999936,546560⟩,
    ⟨1,329,29999865,548008⟩,
    ⟨1,338,10000068,550560⟩,
    ⟨1,342,10000080,551672⟩,
    ⟨1,361,10000061,556784⟩,
    ⟨1,382,9999996,562130⟩,
    ⟨1,392,9999920,564573⟩,
    ⟨1,414,10000170,569736⟩,
    ⟨1,431,10000062,573541⟩,
    ⟨1,449,10000128,577409⟩,
    ⟨1,455,39999960,578664⟩,
    ⟨1,461,10000012,579903⟩,
    ⟨1,474,6672972,582532⟩,
    ⟨1,501,9999960,587770⟩,
    ⟨1,507,10000068,588896⟩,
    ⟨1,514,19999740,590192⟩,
    ⟨1,536,4825608,594155⟩,
    ⟨1,543,26673246,595382⟩,
    ⟨1,573,14312967,600466⟩,
    ⟨1,581,28288890,601777⟩,
    ⟨1,597,9999750,604345⟩,
    ⟨1,622,9999894,608224⟩,
    ⟨1,630,29999970,609432⟩,
    ⟨1,675,5148225,615956⟩,
    ⟨1,684,12780540,617208⟩,
    ⟨1,693,23004135,618444⟩,
    ⟨1,712,10000040,621001⟩,
    ⟨1,732,19999704,623620⟩,
    ⟨1,752,20000192,626169⟩,
    ⟨1,762,50000154,627418⟩,
    ⟨1,805,9999710,632608⟩,
    ⟨1,838,34170288,636407⟩,
    ⟨1,850,29999900,637751⟩,
    ⟨1,885,40258650,641566⟩,
    ⟨1,960,10000320,649257⟩,
    ⟨1,1028,10000384,655728⟩,
    ⟨1,1042,20000148,657007⟩,
    ⟨1,1056,23003904,658269⟩,
    ⟨1,1070,3326630,659514⟩,
    ⟨1,1100,10000100,662129⟩,
    ⟨1,1130,59960060,664673⟩,
    ⟨1,1145,25686930,665919⟩,
    ⟨1,1161,2641275,667231⟩,
    ⟨1,1209,39900627,671062⟩,
    ⟨1,1226,40098782,672382⟩,
    ⟨1,1260,23327640,674968⟩,
    ⟨1,1294,16423448,677486⟩,
    ⟨1,1312,12601760,678792⟩,
    ⟨1,1348,4851452,681351⟩,
    ⟨1,1385,10322405,683912⟩,
    ⟨1,1482,30000126,690312⟩,
    ⟨1,1586,14423084,696724⟩,
    ⟨1,1608,1847592,698027⟩,
    ⟨1,1630,2964970,699312⟩,
    ⟨1,1652,9388316,700579⟩,
    ⟨1,1675,37736075,701886⟩,
    ⟨1,1698,2884902,703176⟩,
    ⟨1,1768,6672432,706995⟩,
    ⟨1,1792,6194944,708270⟩,
    ⟨1,1842,14170506,710872⟩,
    ⟨1,1867,26843726,712147⟩,
    ⟨1,1918,20000904,714695⟩,
    ⟨1,1945,63103580,716017⟩,
    ⟨1,1998,33226740,718559⟩,
    ⟨1,2109,978576,723671⟩,
    ⟨1,2168,37918320,726279⟩,
    ⟨1,2227,58093522,728818⟩,
    ⟨1,2351,54879393,733941⟩,
    ⟨1,2416,34430416,736520⟩,
    ⟨1,2449,25829603,737802⟩,
    ⟨1,2551,441323,741660⟩,
    ⟨1,2586,53835348,742949⟩,
    ⟨1,2621,1250217,744220⟩,
    ⟨1,2730,30109170,748072⟩]

private def tail : List Tail := ⟨7500,2468949939⟩ :: [
    ⟨22,252⟩,
    ⟨102,3494⟩,
    ⟨1884,6652286⟩,
    ⟨1893,24543485⟩,
    ⟨1943,10131376⟩,
    ⟨4896,23577813⟩]

private def early : List Tail := [
    ⟨22,252⟩,
    ⟨102,3494⟩,
    ⟨1884,6652286⟩,
    ⟨1893,24543485⟩,
    ⟨1943,10131376⟩,
    ⟨4896,23577813⟩]
private def late : List Tail := [
    ⟨7510,123468441⟩,
    ⟨8998,29756322⟩,
    ⟨12914,26722479⟩,
    ⟨14142,49489435⟩,
    ⟨16647,42572313⟩,
    ⟨22947,25809004⟩,
    ⟨32720,54879202⟩,
    ⟨67330,79384564⟩,
    ⟨108670,63985637⟩,
    ⟨120000,1907973836⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨25,12⟩,
    ⟨25,7⟩]

private theorem posPiece0 : Sharp.ratedOK 125 40000 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 125 40000 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 125 40000 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 125 40000 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 125 40000 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 125 40000 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 125 10000000 373325 40000 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 30 35 60 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 24052757 2523813267 2730 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 30 35 60 10000000 37 1 1 0 7501 2523813267 25 2730 = true := by
  decide +kernel

private theorem win25_12_0 :
    Fast6.window (raw pos) (raw neg) tail 30 35 60 10000000 43 25 12 0 3601 2523813267 27 2730 = true := by
  decide +kernel

private theorem win25_7_0 :
    Fast6.window (raw pos) (raw neg) tail 30 35 60 10000000 41 25 7 0 2101 2523813267 26 2730 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 30 35 60 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win25_12_0)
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
      (Bands.reduced (raw neg) (raw pos) 0 1) 24052757 2518813267 2730 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) (early ++ late)
      (((raw neg).take 0).map Term.w).sum 38 2 3750 7500 24052757 2518813267 25 2730 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7500 15000 :=
  (Bands.prune (j:=1) (k:=0) (s:=3750) (t:=7500) (u:=2)
      (by decide) (l:=7500) (h:=15000) rfl rfl posRate1 negRate0
      (Fast6.endpoints rates0 band0_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) 19252757 2507346601 2730 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 39 3 5000 10000 19252757 2507346601 25 2730 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 15000 30000 :=
  (Bands.prune (j:=2) (k:=1) (s:=5000) (t:=10000) (u:=3)
      (by decide) (l:=15000) (h:=30000) rfl rfl posRate2 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem negRate2 :
    Bands.exactRates ((raw neg).take 2) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) 16452757 2504546601 2730 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) (early ++ late)
      (((raw neg).take 2).map Term.w).sum 40 5 6000 12000 16452757 2504546601 25 2730 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 30000 60000 :=
  (Bands.prune (j:=2) (k:=2) (s:=6000) (t:=12000) (u:=5)
      (by decide) (l:=30000) (h:=60000) rfl rfl posRate2 negRate2
      (Fast6.endpoints rates2 band2_0))

private theorem posRate3 :
    Bands.exactRates ((raw pos).take 3) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 3 4)
      (Bands.reduced (raw neg) (raw pos) 4 3) 14290853 2493813271 2730 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 3 4)
      (Bands.reduced (raw neg) (raw pos) 4 3) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 41 10 6000 12000 14290853 2493813271 25 2730 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 60000 120000 :=
  (Bands.prune (j:=3) (k:=4) (s:=6000) (t:=12000) (u:=10)
      (by decide) (l:=60000) (h:=120000) rfl rfl posRate3 negRate4
      (Fast6.endpoints rates3 band3_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7500 120000 :=
  (Bands.join
      (Bands.join
      segment0
      segment1)
      (Bands.join
      segment2
      segment3))

theorem f6_7_12 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (30*k) (35*k+s) (60*k) (373325^k) A B D := by
  refine Sharp.common_of_sweep (x:=30) (y:=35) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f6_12_7 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (30*k) (60*k+s) (35*k) (373325^k) A B D := by
  refine Sharp.common_of_sweep (x:=30) (y:=60) (z:=35) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (30*k) (60*k) (35*k) q = doubleCarry (30*k) (35*k) (60*k) q := by
    unfold doubleCarry
    rw [show 30*k + 60*k + 35*k = 30*k + 35*k + 60*k by ac_rfl,
      show 30*k/q + 60*k/q + 35*k/q = 30*k/q + 35*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_6_12 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (35*k) (30*k+s) (60*k) (373325^k) A B D := by
  refine Sharp.common_of_sweep (x:=35) (y:=30) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (35*k) (30*k) (60*k) q = doubleCarry (30*k) (35*k) (60*k) q := by
    unfold doubleCarry
    rw [show 35*k + 30*k + 60*k = 30*k + 35*k + 60*k by ac_rfl,
      show 35*k/q + 30*k/q + 60*k/q = 30*k/q + 35*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_12_6 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (35*k) (60*k+s) (30*k) (373325^k) A B D := by
  refine Sharp.common_of_sweep (x:=35) (y:=60) (z:=30) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (35*k) (60*k) (30*k) q = doubleCarry (30*k) (35*k) (60*k) q := by
    unfold doubleCarry
    rw [show 35*k + 60*k + 30*k = 30*k + 35*k + 60*k by ac_rfl,
      show 35*k/q + 60*k/q + 30*k/q = 30*k/q + 35*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f12_6_7 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (30*k+s) (35*k) (373325^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=30) (z:=35) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (30*k) (35*k) q = doubleCarry (30*k) (35*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 30*k + 35*k = 30*k + 35*k + 60*k by ac_rfl,
      show 60*k/q + 30*k/q + 35*k/q = 30*k/q + 35*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f12_7_6 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (35*k+s) (30*k) (373325^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=35) (z:=30) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (35*k) (30*k) q = doubleCarry (30*k) (35*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 35*k + 30*k = 30*k + 35*k + 60*k by ac_rfl,
      show 60*k/q + 35*k/q + 30*k/q = 30*k/q + 35*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
