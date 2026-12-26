module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (2, 6, 9)

The floor estimates use 310 rational frequencies and end at
57120. The coefficient bound applies at every index from 42016.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,8,65536⟩,
    ⟨1,5,10000000,152169⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨1,8,10000000,196607⟩,
    ⟨1,11,10000001,226717⟩,
    ⟨1,13,10000003,242512⟩,
    ⟨1,17,9999995,267875⟩,
    ⟨3,68,10000012,295075⟩,
    ⟨9,238,10000046,309650⟩,
    ⟨3,85,9999995,316173⟩,
    ⟨1,30,9999990,321577⟩,
    ⟨1,31,10000011,324678⟩,
    ⟨9,340,10000080,343373⟩,
    ⟨3,119,10000046,347986⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨2,85,9999995,354509⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨1,50,10000000,369875⟩,
    ⟨9,476,9999808,375186⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨1,59,10000028,385524⟩,
    ⟨9,544,9999808,387811⟩,
    ⟨3,187,10000012,390721⟩,
    ⟨1,67,10000018,397547⟩,
    ⟨1,70,9999990,401688⟩,
    ⟨6,425,9999825,402807⟩,
    ⟨1,73,9999978,405656⟩,
    ⟨3,221,10000029,406515⟩,
    ⟨1,76,10000004,409464⟩,
    ⟨1,79,9999978,413124⟩,
    ⟨1,81,10000017,415488⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨9,748,10000012,417921⟩,
    ⟨1,92,10000032,427528⟩,
    ⟨2,187,10000012,429057⟩,
    ⟨9,850,10000250,430007⟩,
    ⟨3,289,19999956,431879⟩,
    ⟨9,884,9999808,433715⟩,
    ⟨1,101,10000010,436352⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨1,107,10000006,441808⟩,
    ⟨1,109,9999987,443559⟩,
    ⟨1,110,19999980,444423⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨9,1105,10000250,454813⟩,
    ⟨3,374,10000012,456257⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨9,1156,19999956,459079⟩,
    ⟨1,130,19999980,460217⟩,
    ⟨3,391,9999825,460460⟩,
    ⟨1,132,10000056,461661⟩,
    ⟨1,144,9999936,469888⟩,
    ⟨2,289,9999978,470215⟩,
    ⟨9,1309,9999451,470831⟩,
    ⟨1,147,9999969,471837⟩,
    ⟨1,149,9999986,473115⟩,
    ⟨1,151,9999975,474376⟩,
    ⟨6,935,19999650,477355⟩,
    ⟨1,160,10000000,479849⟩,
    ⟨9,1462,10000080,481283⟩,
    ⟨3,493,10000012,482376⟩,
    ⟨1,167,9999960,483898⟩,
    ⟨1,170,10000080,485581⟩,
    ⟨9,1547,19999616,486626⟩,
    ⟨9,1564,10000216,487659⟩,
    ⟨1,175,10000025,488322⟩,
    ⟨3,527,9999825,488682⟩,
    ⟨1,178,10000040,489929⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨1,183,10000035,492548⟩,
    ⟨1,190,10000080,496098⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨2,391,9999825,498796⟩,
    ⟨9,1768,9999808,499251⟩,
    ⟨9,1870,10000760,504554⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,225,9999900,512083⟩,
    ⟨1,231,19999980,514572⟩,
    ⟨1,234,9999990,515792⟩,
    ⟨1,241,20000108,518579⟩,
    ⟨1,244,5349212,519748⟩,
    ⟨1,268,9999884,528619⟩,
    ⟨1,272,19999888,530019⟩,
    ⟨1,279,3545532,532422⟩,
    ⟨1,311,20000099,542688⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,347,9999846,553044⟩,
    ⟨1,357,9786084,555730⟩,
    ⟨1,361,10213773,556784⟩,
    ⟨1,382,9999996,562130⟩,
    ⟨1,397,10000033,565771⟩,
    ⟨1,403,10000042,567190⟩,
    ⟨1,414,9684702,569736⟩,
    ⟨1,420,20315400,571096⟩,
    ⟨1,443,20000121,576137⟩,
    ⟨1,455,29999970,578664⟩,
    ⟨1,494,5349032,586440⟩,
    ⟨1,501,9999960,587770⟩,
    ⟨1,521,10000074,591471⟩,
    ⟨1,543,19999776,595382⟩,
    ⟨1,566,10000088,599304⟩,
    ⟨1,573,25462401,600466⟩,
    ⟨1,597,48082977,604345⟩,
    ⟨1,605,28973450,605604⟩,
    ⟨1,630,15463350,609432⟩,
    ⟨1,639,25349130,610774⟩,
    ⟨1,666,9999990,614686⟩,
    ⟨1,703,10000175,619798⟩,
    ⟨1,732,4651128,623620⟩,
    ⟨1,742,5349078,624903⟩,
    ⟨1,752,10000096,626169⟩,
    ⟨1,762,9999726,627418⟩,
    ⟨1,805,20000225,632608⟩,
    ⟨1,827,20315255,635158⟩,
    ⟨1,850,4500750,637751⟩,
    ⟨1,873,8898489,640276⟩,
    ⟨1,922,11763798,645439⟩,
    ⟨1,934,30000080,646661⟩,
    ⟨1,960,15402240,649257⟩,
    ⟨1,1014,60000408,654432⟩,
    ⟨1,1056,24001824,658269⟩,
    ⟨1,1085,24774890,660830⟩,
    ⟨1,1100,36119600,662129⟩,
    ⟨1,1130,19999870,664673⟩,
    ⟨1,1177,1177,668526⟩,
    ⟨1,1226,14650700,672382⟩,
    ⟨1,1243,4840242,673684⟩,
    ⟨1,1277,30000561,676236⟩,
    ⟨1,1294,24650700,677486⟩,
    ⟨1,1312,7698816,678792⟩,
    ⟨1,1385,23229220,683912⟩,
    ⟨1,1423,6003637,686471⟩,
    ⟨1,1462,52270886,689027⟩,
    ⟨1,1482,28200978,690312⟩,
    ⟨1,1503,12801051,691642⟩,
    ⟨1,1544,24548056,694187⟩,
    ⟨1,1586,10648404,696724⟩,
    ⟨1,1675,9999750,701886⟩,
    ⟨1,1744,55281312,705703⟩,
    ⟨1,1768,18898152,706995⟩,
    ⟨1,1842,20000436,710872⟩,
    ⟨1,1867,39785770,712147⟩,
    ⟨1,1945,46454380,716017⟩,
    ⟨1,1971,10000854,717272⟩,
    ⟨1,2025,10471275,719828⟩,
    ⟨1,2053,37300957,721126⟩,
    ⟨1,2109,57453378,723671⟩,
    ⟨1,2138,49785468,724962⟩,
    ⟨1,2227,29999917,728818⟩,
    ⟨1,2288,2304016,731373⟩,
    ⟨1,2351,6904887,733941⟩,
    ⟨1,2384,45565392,735259⟩,
    ⟨1,2416,68684464,736520⟩,
    ⟨1,2551,51956217,741660⟩,
    ⟨1,2586,21078486,742949⟩,
    ⟨1,2657,21760830,745510⟩,
    ⟨1,2693,24468598,746782⟩]

private def neg : List Rated := [
    ⟨3,17,9999995,164003⟩,
    ⟨9,68,10000012,191203⟩,
    ⟨2,17,9999995,202339⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨9,119,10000046,244114⟩,
    ⟨6,85,9999995,250637⟩,
    ⟨1,21,9999990,287854⟩,
    ⟨9,221,10000029,302643⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨6,187,10000012,325185⟩,
    ⟨9,289,9999978,328007⟩,
    ⟨1,35,20000015,336152⟩,
    ⟨1,40,10000000,348777⟩,
    ⟨9,374,10000012,352385⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨9,425,9999825,364471⟩,
    ⟨6,289,9999978,366343⟩,
    ⟨1,55,19999980,378887⟩,
    ⟨1,56,9999976,380590⟩,
    ⟨9,527,9999825,384809⟩,
    ⟨1,60,10000020,387113⟩,
    ⟨1,65,9999990,394681⟩,
    ⟨6,391,9999825,394924⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨9,680,10000080,408909⟩,
    ⟨1,77,19999980,410700⟩,
    ⟨3,238,10000046,413522⟩,
    ⟨9,731,10000080,415747⟩,
    ⟨6,493,10000012,416840⟩,
    ⟨1,85,19999990,420045⟩,
    ⟨1,88,9999968,423325⟩,
    ⟨1,91,19999980,426494⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨9,901,10000199,435516⟩,
    ⟨1,104,10000016,439120⟩,
    ⟨9,986,10000012,444040⟩,
    ⟨1,112,10000032,446126⟩,
    ⟨3,340,10000080,447245⟩,
    ⟨9,1037,9999791,448808⟩,
    ⟨6,697,9999859,449580⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨1,123,10000023,454984⟩,
    ⟨1,125,10000000,456509⟩,
    ⟨9,1139,10000420,457678⟩,
    ⟨1,128,10000000,458752⟩,
    ⟨9,1190,9999570,461820⟩,
    ⟨6,799,10000284,462493⟩,
    ⟨9,1207,9999995,463161⟩,
    ⟨1,136,9999944,464483⟩,
    ⟨1,143,9999990,469229⟩,
    ⟨1,145,10000070,470542⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨9,1343,9999978,473256⟩,
    ⟨1,150,10000050,473747⟩,
    ⟨6,901,10000199,473852⟩,
    ⟨1,152,9999928,475000⟩,
    ⟨1,155,19999960,476848⟩,
    ⟨3,476,9999808,479058⟩,
    ⟨1,162,9999936,481024⟩,
    ⟨6,1003,9999910,483992⟩,
    ⟨9,1513,9999417,484525⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨9,1598,10000284,489693⟩,
    ⟨3,544,9999808,491683⟩,
    ⟨9,1649,9999536,492663⟩,
    ⟨1,184,10000032,493064⟩,
    ⟨9,1666,9999332,493633⟩,
    ⟨1,187,20000024,494593⟩,
    ⟨9,1751,9999961,498338⟩,
    ⟨1,196,9999920,499037⟩,
    ⟨6,1207,9999995,501497⟩,
    ⟨9,1819,10000862,501940⟩,
    ⟨1,205,20000005,503282⟩,
    ⟨1,210,19999980,505560⟩,
    ⟨1,213,9999924,506901⟩,
    ⟨1,216,20000088,508224⟩,
    ⟨1,247,15349321,520904⟩,
    ⟨1,254,9999980,523546⟩,
    ⟨1,264,10000056,527197⟩,
    ⟨1,287,5462758,535095⟩,
    ⟨1,291,9999924,536403⟩,
    ⟨1,295,28082820,537694⟩,
    ⟨1,329,19999910,548008⟩,
    ⟨1,342,20000160,551672⟩,
    ⟨1,366,9999852,558084⟩,
    ⟨1,371,9999934,559367⟩,
    ⟨1,376,10000096,560633⟩,
    ⟨1,387,9999306,563359⟩,
    ⟨1,392,784,564573⟩,
    ⟨1,425,20000075,572215⟩,
    ⟨1,461,1764247,579903⟩,
    ⟨1,468,26906256,581328⟩,
    ⟨1,474,6003210,582532⟩,
    ⟨1,481,5326594,583918⟩,
    ⟨1,487,15349266,585090⟩,
    ⟨1,507,10000068,588896⟩,
    ⟨1,514,39999994,590192⟩,
    ⟨1,528,9999792,592733⟩,
    ⟨1,536,29999920,594155⟩,
    ⟨1,558,3545532,597958⟩,
    ⟨1,581,10000172,601777⟩,
    ⟨1,589,20000084,603070⟩,
    ⟨1,622,9785926,608224⟩,
    ⟨1,648,29999808,612096⟩,
    ⟨1,675,14989050,615956⟩,
    ⟨1,684,15011064,617208⟩,
    ⟨1,693,19999980,618444⟩,
    ⟨1,712,9786440,621001⟩,
    ⟨1,722,213712,622320⟩,
    ⟨1,773,773,628773⟩,
    ⟨1,783,9998910,629988⟩,
    ⟨1,794,20000066,631307⟩,
    ⟨1,816,20000160,633892⟩,
    ⟨1,861,22899156,638967⟩,
    ⟨1,885,815970,641566⟩,
    ⟨1,897,20000409,642840⟩,
    ⟨1,909,29999727,644096⟩,
    ⟨1,947,7166896,647968⟩,
    ⟨1,987,19999581,651880⟩,
    ⟨1,1028,14761052,655728⟩,
    ⟨1,1042,40000296,657007⟩,
    ⟨1,1115,19999755,663409⟩,
    ⟨1,1145,20857320,665919⟩,
    ⟨1,1161,9279873,667231⟩,
    ⟨1,1193,19999452,669802⟩,
    ⟨1,1209,68973450,671062⟩,
    ⟨1,1260,25167240,674968⟩,
    ⟨1,1330,27698580,680080⟩,
    ⟨1,1348,5010516,681351⟩,
    ⟨1,1404,43094376,685200⟩,
    ⟨1,1443,19210659,687790⟩,
    ⟨1,1523,24247683,692892⟩,
    ⟨1,1608,28022616,698027⟩,
    ⟨1,1652,10116848,700579⟩,
    ⟨1,1698,4095576,703176⟩,
    ⟨1,1792,7010304,708270⟩,
    ⟨1,1817,78974088,709580⟩,
    ⟨1,1892,10737100,713404⟩,
    ⟨1,1918,80076500,714695⟩,
    ⟨1,1998,14537448,718559⟩,
    ⟨1,2081,16383713,722407⟩,
    ⟨1,2168,94561656,726279⟩,
    ⟨1,2197,46119424,727536⟩,
    ⟨1,2258,40000470,730125⟩,
    ⟨1,2320,403680,732686⟩,
    ⟨1,2449,27570842,737802⟩,
    ⟨1,2483,108385433,739106⟩,
    ⟨1,2621,12161440,744220⟩,
    ⟨1,2730,16456440,748072⟩]

private def tail : List Tail := ⟨7140,2422370445⟩ :: [
    ⟨2,4472⟩,
    ⟨1781,21071980⟩,
    ⟨3042,41072537⟩]

private def early : List Tail := [
    ⟨2,4472⟩,
    ⟨1781,21071980⟩,
    ⟨3042,41072537⟩]
private def late : List Tail := [
    ⟨7148,157695117⟩,
    ⟨10556,130063995⟩,
    ⟨19356,284121673⟩,
    ⟨57120,1788340671⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨17,9⟩,
    ⟨17,6⟩]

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

private theorem upper : Sharp.budget pos neg (early ++ late) 119 10000000 102 42016 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 14 42 63 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 18234988 2491050473 2730 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 14 42 63 10000000 37 1 1 0 7141 2491050473 25 2730 = true := by
  decide +kernel

private theorem win17_9_0 :
    Fast6.window (raw pos) (raw neg) tail 14 42 63 10000000 42 17 9 0 3781 2491050473 27 2730 = true := by
  decide +kernel

private theorem win17_6_0 :
    Fast6.window (raw pos) (raw neg) tail 14 42 63 10000000 41 17 6 0 2521 2491050473 26 2730 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 14 42 63 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win17_9_0)
      (Packed.cons (Fast6.window_sound rates win17_6_0)
      Packed.nil)))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate0 :
    Bands.exactRates ((raw neg).take 0) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) 18234988 2491050469 2730 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) (early ++ late)
      (((raw neg).take 0).map Term.w).sum 37 4 1785 3570 18234988 2491050469 24 2730 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7140 14280 :=
  (Bands.prune (j:=1) (k:=0) (s:=1785) (t:=3570) (u:=4)
      (by decide) (l:=7140) (h:=14280) rfl rfl posRate1 negRate0
      (Fast6.endpoints rates0 band0_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) 16470283 2481285764 2730 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 38 6 2380 4760 16470283 2481285764 24 2730 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 14280 28560 :=
  (Bands.prune (j:=2) (k:=1) (s:=2380) (t:=4760) (u:=6)
      (by decide) (l:=14280) (h:=28560) rfl rfl posRate2 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem posRate7 :
    Bands.exactRates ((raw pos).take 7) = true := by
  decide +kernel

private theorem negRate6 :
    Bands.exactRates ((raw neg).take 6) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 7 6)
      (Bands.reduced (raw neg) (raw pos) 6 7) 11508094 2431268707 2730 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 7 6)
      (Bands.reduced (raw neg) (raw pos) 6 7) (early ++ late)
      (((raw neg).take 6).map Term.w).sum 39 17 1680 3360 11508094 2431268707 24 2730 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 28560 57120 :=
  (Bands.prune (j:=7) (k:=6) (s:=1680) (t:=3360) (u:=17)
      (by decide) (l:=28560) (h:=57120) rfl rfl posRate7 negRate6
      (Fast6.endpoints rates2 band2_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7140 57120 :=
  (Bands.join
      segment0
      (Bands.join
      segment1
      segment2))

theorem f2_6_9 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (14*k) (42*k+s) (63*k) (102^k) A B D := by
  refine Sharp.common_of_sweep (x:=14) (y:=42) (z:=63) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f2_9_6 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (14*k) (63*k+s) (42*k) (102^k) A B D := by
  refine Sharp.common_of_sweep (x:=14) (y:=63) (z:=42) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (14*k) (63*k) (42*k) q = doubleCarry (14*k) (42*k) (63*k) q := by
    unfold doubleCarry
    rw [show 14*k + 63*k + 42*k = 14*k + 42*k + 63*k by ac_rfl,
      show 14*k/q + 63*k/q + 42*k/q = 14*k/q + 42*k/q + 63*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f6_2_9 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (42*k) (14*k+s) (63*k) (102^k) A B D := by
  refine Sharp.common_of_sweep (x:=42) (y:=14) (z:=63) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (42*k) (14*k) (63*k) q = doubleCarry (14*k) (42*k) (63*k) q := by
    unfold doubleCarry
    rw [show 42*k + 14*k + 63*k = 14*k + 42*k + 63*k by ac_rfl,
      show 42*k/q + 14*k/q + 63*k/q = 14*k/q + 42*k/q + 63*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f6_9_2 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (42*k) (63*k+s) (14*k) (102^k) A B D := by
  refine Sharp.common_of_sweep (x:=42) (y:=63) (z:=14) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (42*k) (63*k) (14*k) q = doubleCarry (14*k) (42*k) (63*k) q := by
    unfold doubleCarry
    rw [show 42*k + 63*k + 14*k = 14*k + 42*k + 63*k by ac_rfl,
      show 42*k/q + 63*k/q + 14*k/q = 14*k/q + 42*k/q + 63*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f9_2_6 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (63*k) (14*k+s) (42*k) (102^k) A B D := by
  refine Sharp.common_of_sweep (x:=63) (y:=14) (z:=42) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (63*k) (14*k) (42*k) q = doubleCarry (14*k) (42*k) (63*k) q := by
    unfold doubleCarry
    rw [show 63*k + 14*k + 42*k = 14*k + 42*k + 63*k by ac_rfl,
      show 63*k/q + 14*k/q + 42*k/q = 14*k/q + 42*k/q + 63*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f9_6_2 {k s : ℕ} (hk : 42016 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (63*k) (42*k+s) (14*k) (102^k) A B D := by
  refine Sharp.common_of_sweep (x:=63) (y:=42) (z:=14) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (63*k) (42*k) (14*k) q = doubleCarry (14*k) (42*k) (63*k) q := by
    unfold doubleCarry
    rw [show 63*k + 42*k + 14*k = 14*k + 42*k + 63*k by ac_rfl,
      show 63*k/q + 42*k/q + 14*k/q = 14*k/q + 42*k/q + 63*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
