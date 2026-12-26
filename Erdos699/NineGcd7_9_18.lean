module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (7, 9, 18)

The floor estimates use 300 rational frequencies and end at
48960. The coefficient bound applies at every index from 36764.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,3,9999999,103872⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨1,11,10000001,226717⟩,
    ⟨1,13,10000003,242512⟩,
    ⟨1,18,10000008,273280⟩,
    ⟨9,170,10000080,277837⟩,
    ⟨1,24,10000008,300480⟩,
    ⟨9,238,10000046,309650⟩,
    ⟨1,29,10000012,318372⟩,
    ⟨1,30,9999990,321577⟩,
    ⟨1,32,10000000,327680⟩,
    ⟨1,37,9999990,341406⟩,
    ⟨3,119,10000046,347986⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨1,43,9999994,355615⟩,
    ⟨7,306,10000080,357173⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨1,63,9999990,391727⟩,
    ⟨9,578,9999978,393543⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨9,595,10000165,396284⟩,
    ⟨1,67,10000018,397547⟩,
    ⟨1,71,9999995,403029⟩,
    ⟨7,510,20000160,405471⟩,
    ⟨1,78,9999990,411920⟩,
    ⟨1,79,9999978,413124⟩,
    ⟨1,81,10000017,415488⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨1,85,9999995,420045⟩,
    ⟨9,782,10000216,422123⟩,
    ⟨1,92,10000032,427528⟩,
    ⟨9,833,10000165,428097⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨1,100,10000000,435411⟩,
    ⟨1,101,10000010,436352⟩,
    ⟨1,102,19999956,437284⟩,
    ⟨9,935,9999825,439018⟩,
    ⟨1,105,19999980,440024⟩,
    ⟨1,108,10000044,442688⟩,
    ⟨1,109,9999987,443559⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨1,117,9999990,450256⟩,
    ⟨7,850,10000250,453768⟩,
    ⟨9,1105,10000250,454813⟩,
    ⟨3,374,10000012,456257⟩,
    ⟨1,130,9999990,460217⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,132,10000056,461661⟩,
    ⟨1,135,9999990,463786⟩,
    ⟨1,138,10000032,465864⟩,
    ⟨1,139,9999938,466546⟩,
    ⟨3,425,9999825,468343⟩,
    ⟨1,147,9999969,471837⟩,
    ⟨1,149,9999986,473115⟩,
    ⟨1,151,9999975,474376⟩,
    ⟨9,1394,10000556,476780⟩,
    ⟨9,1445,20000245,480177⟩,
    ⟨9,1462,10000080,481283⟩,
    ⟨1,165,9999990,482759⟩,
    ⟨9,1547,9999808,486626⟩,
    ⟨1,173,9999919,487235⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨7,1326,20000058,495813⟩,
    ⟨1,195,9999990,498553⟩,
    ⟨1,199,9999949,500473⟩,
    ⟨9,1802,9999298,501052⟩,
    ⟨1,207,9999963,504200⟩,
    ⟨1,222,19999980,510814⟩,
    ⟨1,225,9999900,512083⟩,
    ⟨1,231,19999980,514572⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,251,10000091,522423⟩,
    ⟨1,257,9999870,524656⟩,
    ⟨1,272,10000080,530019⟩,
    ⟨1,275,39891500,531057⟩,
    ⟨1,279,1245456,532422⟩,
    ⟨1,283,8862994,533768⟩,
    ⟨1,295,9999910,537694⟩,
    ⟨1,316,9584912,544196⟩,
    ⟨1,347,9999846,553044⟩,
    ⟨1,352,9999968,554397⟩,
    ⟨1,357,30000138,555730⟩,
    ⟨1,366,9999852,558084⟩,
    ⟨1,387,29999853,563359⟩,
    ⟨1,397,19169542,565771⟩,
    ⟨1,403,20830667,567190⟩,
    ⟨1,420,10000200,571096⟩,
    ⟨1,425,9999825,572215⟩,
    ⟨1,431,20000124,573541⟩,
    ⟨1,443,2048875,576137⟩,
    ⟨1,455,9999990,578664⟩,
    ⟨1,461,20000024,579903⟩,
    ⟨1,481,7120724,583918⟩,
    ⟨1,494,10000042,586440⟩,
    ⟨1,501,19999920,587770⟩,
    ⟨1,558,18754380,597958⟩,
    ⟨1,566,11137182,599304⟩,
    ⟨1,581,415415,601777⟩,
    ⟨1,597,9584835,604345⟩,
    ⟨1,605,10000045,605604⟩,
    ⟨1,614,19999822,607000⟩,
    ⟨1,622,30000304,608224⟩,
    ⟨1,630,29999970,609432⟩,
    ⟨1,648,10415304,612096⟩,
    ⟨1,666,17120862,614686⟩,
    ⟨1,684,30000240,617208⟩,
    ⟨1,742,29999802,624903⟩,
    ⟨1,783,9999693,629988⟩,
    ⟨1,827,10000084,635158⟩,
    ⟨1,838,4206760,636407⟩,
    ⟨1,873,415548,640276⟩,
    ⟨1,897,39584610,642840⟩,
    ⟨1,909,2048886,644096⟩,
    ⟨1,934,19999742,646661⟩,
    ⟨1,973,49999551,650529⟩,
    ⟨1,1000,20000000,653117⟩,
    ⟨1,1014,20000136,654432⟩,
    ⟨1,1056,12103872,658269⟩,
    ⟨1,1085,49584500,660830⟩,
    ⟨1,1177,19999584,668526⟩,
    ⟨1,1209,3438396,671062⟩,
    ⟨1,1294,29584722,677486⟩,
    ⟨1,1312,29584288,678792⟩,
    ⟨1,1404,38257596,685200⟩,
    ⟨1,1443,61219275,687790⟩,
    ⟨1,1462,30415448,689027⟩,
    ⟨1,1482,803244,690312⟩,
    ⟨1,1544,40000408,694187⟩,
    ⟨1,1586,7896694,696724⟩,
    ⟨1,1652,30000320,700579⟩,
    ⟨1,1675,15793575,701886⟩,
    ⟨1,1721,19999741,704448⟩,
    ⟨1,1744,11660384,705703⟩,
    ⟨1,1867,28059143,712147⟩,
    ⟨1,1892,59999104,713404⟩,
    ⟨1,1998,2879118,718559⟩,
    ⟨1,2025,46289475,719828⟩,
    ⟨1,2053,1328291,721126⟩,
    ⟨1,2081,29196430,722407⟩,
    ⟨1,2109,47482026,723671⟩,
    ⟨1,2197,10415977,727536⟩,
    ⟨1,2288,22880000,731373⟩,
    ⟨1,2351,9251185,733941⟩,
    ⟨1,2384,28114512,735259⟩,
    ⟨1,2416,56894384,736520⟩,
    ⟨1,2551,35344105,741660⟩,
    ⟨1,2586,40000248,742949⟩,
    ⟨1,2657,8863752,745510⟩,
    ⟨1,2693,31136466,746782⟩]

private def neg : List Rated := [
    ⟨1,2,46,65536⟩,
    ⟨9,34,10000012,125667⟩,
    ⟨1,6,10000002,169408⟩,
    ⟨9,85,9999995,212301⟩,
    ⟨9,119,10000046,244114⟩,
    ⟨7,102,9999978,253301⟩,
    ⟨1,21,20000001,287854⟩,
    ⟨7,170,10000080,301599⟩,
    ⟨1,27,9999990,311616⟩,
    ⟨9,289,9999978,328007⟩,
    ⟨1,33,9999990,330589⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨1,36,10000008,338816⟩,
    ⟨1,39,20000019,346384⟩,
    ⟨9,391,9999825,356587⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨1,51,9999978,371748⟩,
    ⟨1,55,9999990,378887⟩,
    ⟨1,57,10000023,382264⟩,
    ⟨3,187,10000012,390721⟩,
    ⟨7,442,9999808,391941⟩,
    ⟨1,65,9999990,394681⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨1,74,9999990,406942⟩,
    ⟨1,77,9999990,410700⟩,
    ⟨9,697,9999859,411244⟩,
    ⟨3,238,10000046,413522⟩,
    ⟨9,731,10000080,415747⟩,
    ⟨7,578,9999978,417305⟩,
    ⟨1,87,19999995,422244⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨1,91,19999980,426494⟩,
    ⟨7,646,10000080,427821⟩,
    ⟨1,93,10000011,428550⟩,
    ⟨1,96,10000032,431552⟩,
    ⟨1,99,9999990,434461⟩,
    ⟨9,901,10000199,435516⟩,
    ⟨1,104,10000016,439120⟩,
    ⟨1,111,9999990,445278⟩,
    ⟨9,1003,9999910,445656⟩,
    ⟨1,112,10000032,446126⟩,
    ⟨9,1037,9999791,448808⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨1,120,9999960,452649⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨1,123,20000046,454984⟩,
    ⟨1,126,9999990,457263⟩,
    ⟨1,129,20000031,459487⟩,
    ⟨7,918,9999774,461045⟩,
    ⟨9,1190,9999570,461820⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨9,1207,9999995,463161⟩,
    ⟨1,141,20000004,467897⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨1,143,9999990,469229⟩,
    ⟨9,1343,9999978,473256⟩,
    ⟨7,1054,10000352,474107⟩,
    ⟨1,159,9999987,479257⟩,
    ⟨1,161,10000032,480438⟩,
    ⟨3,493,10000012,482376⟩,
    ⟨9,1513,9999417,484525⟩,
    ⟨1,172,10000080,486687⟩,
    ⟨9,1649,9999536,492663⟩,
    ⟨9,1666,9999332,493633⟩,
    ⟨3,595,10000165,500156⟩,
    ⟨7,1394,10000556,500541⟩,
    ⟨1,201,19999902,501419⟩,
    ⟨9,1819,10000862,501940⟩,
    ⟨1,203,9999983,502355⟩,
    ⟨1,205,9999900,503282⟩,
    ⟨9,1870,10000760,504554⟩,
    ⟨1,209,10000023,505109⟩,
    ⟨1,210,19999980,505560⟩,
    ⟨1,213,9999924,506901⟩,
    ⟨1,216,9999936,508224⟩,
    ⟨1,234,9999990,515792⟩,
    ⟨1,237,9999978,516996⟩,
    ⟨1,254,9999980,523546⟩,
    ⟨1,264,10000056,527197⟩,
    ⟨1,287,9999941,535095⟩,
    ⟨1,291,20415105,536403⟩,
    ⟨1,299,9584744,538968⟩,
    ⟨1,303,9999909,540224⟩,
    ⟨1,320,19584960,545385⟩,
    ⟨1,324,19999872,546560⟩,
    ⟨1,329,19999910,548008⟩,
    ⟨1,342,29999898,551672⟩,
    ⟨1,376,19999816,560633⟩,
    ⟨1,392,9999920,564573⟩,
    ⟨1,408,20000160,568356⟩,
    ⟨1,414,9999756,569736⟩,
    ⟨1,437,9999871,574848⟩,
    ⟨1,449,22049043,577409⟩,
    ⟨1,468,29999736,581328⟩,
    ⟨1,474,7120428,582532⟩,
    ⟨1,487,10000058,585090⟩,
    ⟨1,507,20000136,588896⟩,
    ⟨1,514,19999740,590192⟩,
    ⟨1,528,20000112,592733⟩,
    ⟨1,543,9999888,595382⟩,
    ⟨1,550,39891500,596593⟩,
    ⟨1,589,10000042,603070⟩,
    ⟨1,657,415224,613400⟩,
    ⟨1,675,17120700,615956⟩,
    ⟨1,693,31660398,618444⟩,
    ⟨1,703,10000175,619798⟩,
    ⟨1,722,8339100,622320⟩,
    ⟨1,732,49999992,623620⟩,
    ⟨1,773,19999829,628773⟩,
    ⟨1,794,19169542,631307⟩,
    ⟨1,805,20830180,632608⟩,
    ⟨1,850,4206650,637751⟩,
    ⟨1,885,2048775,641566⟩,
    ⟨1,922,60000072,645439⟩,
    ⟨1,947,12464414,647968⟩,
    ⟨1,960,7536000,649257⟩,
    ⟨1,1028,911836,655728⟩,
    ⟨1,1042,37535966,657007⟩,
    ⟨1,1100,10000100,662129⟩,
    ⟨1,1130,23240710,664673⟩,
    ⟨1,1161,20000547,667231⟩,
    ⟨1,1193,3438226,669802⟩,
    ⟨1,1243,39999740,673684⟩,
    ⟨1,1260,39585420,674968⟩,
    ⟨1,1330,19584250,680080⟩,
    ⟨1,1366,69891390,682606⟩,
    ⟨1,1385,19585285,683912⟩,
    ⟨1,1503,1218933,691642⟩,
    ⟨1,1523,30000054,692892⟩,
    ⟨1,1565,10000350,695464⟩,
    ⟨1,1698,32552358,703176⟩,
    ⟨1,1768,15622048,706995⟩,
    ⟨1,1792,50000384,708270⟩,
    ⟨1,1817,1633483,709580⟩,
    ⟨1,1918,39890564,714695⟩,
    ⟨1,1945,101661260,716017⟩,
    ⟨1,1971,27617652,717272⟩,
    ⟨1,2168,51245016,726279⟩,
    ⟨1,2227,2048840,728818⟩,
    ⟨1,2258,1551246,730125⟩,
    ⟨1,2320,21462320,732686⟩,
    ⟨1,2449,45678748,737802⟩,
    ⟨1,2483,78917189,739106⟩,
    ⟨1,2730,29530410,748072⟩]

private def tail : List Tail := ⟨6120,2366839935⟩ :: [
    ⟨183,1000⟩,
    ⟨1867,23599106⟩,
    ⟨3039,51609298⟩]

private def early : List Tail := [
    ⟨183,1000⟩,
    ⟨1867,23599106⟩,
    ⟨3039,51609298⟩]
private def late : List Tail := [
    ⟨6213,149162762⟩,
    ⟨10707,145340594⟩,
    ⟨17130,185315083⟩,
    ⟨48960,1811812092⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨17,9⟩,
    ⟨34,7⟩]

private theorem posPiece0 : Sharp.ratedOK 136 36764 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 136 36764 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 136 36764 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 136 36764 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 136 36764 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 136 36764 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 136 10000000 73821 36764 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 28 36 72 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 18697536 2430914760 2730 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 28 36 72 10000000 36 1 1 0 6121 2430914760 24 2730 = true := by
  decide +kernel

private theorem win17_9_0 :
    Fast6.window (raw pos) (raw neg) tail 28 36 72 10000000 42 17 9 0 3241 2430914760 27 2730 = true := by
  decide +kernel

private theorem win34_7_0 :
    Fast6.window (raw pos) (raw neg) tail 28 36 72 10000000 40 34 7 0 1261 2430914760 25 2730 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 28 36 72 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win17_9_0)
      (Packed.cons (Fast6.window_sound rates win34_7_0)
      Packed.nil)))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 18697513 2424248071 2730 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 37 3 2040 4080 18697513 2424248071 24 2730 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6120 12240 :=
  (Bands.prune (j:=1) (k:=1) (s:=2040) (t:=4080) (u:=3)
      (by decide) (l:=6120) (h:=12240) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates0 band0_0))

private theorem negRate3 :
    Bands.exactRates ((raw neg).take 3) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 3)
      (Bands.reduced (raw neg) (raw pos) 3 1) 15364203 2420914761 2730 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 3)
      (Bands.reduced (raw neg) (raw pos) 3 1) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 38 6 2040 4080 15364203 2420914761 24 2730 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 12240 24480 :=
  (Bands.prune (j:=1) (k:=3) (s:=2040) (t:=4080) (u:=6)
      (by decide) (l:=12240) (h:=24480) rfl rfl posRate1 negRate3
      (Fast6.endpoints rates1 band1_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 4)
      (Bands.reduced (raw neg) (raw pos) 4 2) 13935632 2410914764 2730 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 4)
      (Bands.reduced (raw neg) (raw pos) 4 2) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 39 10 2448 4896 13935632 2410914764 24 2730 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 24480 48960 :=
  (Bands.prune (j:=2) (k:=4) (s:=2448) (t:=4896) (u:=10)
      (by decide) (l:=24480) (h:=48960) rfl rfl posRate2 negRate4
      (Fast6.endpoints rates2 band2_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6120 48960 :=
  (Bands.join
      segment0
      (Bands.join
      segment1
      segment2))

theorem f7_9_18 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (28*k) (36*k+s) (72*k) (73821^k) A B D := by
  refine Sharp.common_of_sweep (x:=28) (y:=36) (z:=72) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_18_9 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (28*k) (72*k+s) (36*k) (73821^k) A B D := by
  refine Sharp.common_of_sweep (x:=28) (y:=72) (z:=36) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (28*k) (72*k) (36*k) q = doubleCarry (28*k) (36*k) (72*k) q := by
    unfold doubleCarry
    rw [show 28*k + 72*k + 36*k = 28*k + 36*k + 72*k by ac_rfl,
      show 28*k/q + 72*k/q + 36*k/q = 28*k/q + 36*k/q + 72*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f9_7_18 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (36*k) (28*k+s) (72*k) (73821^k) A B D := by
  refine Sharp.common_of_sweep (x:=36) (y:=28) (z:=72) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (36*k) (28*k) (72*k) q = doubleCarry (28*k) (36*k) (72*k) q := by
    unfold doubleCarry
    rw [show 36*k + 28*k + 72*k = 28*k + 36*k + 72*k by ac_rfl,
      show 36*k/q + 28*k/q + 72*k/q = 28*k/q + 36*k/q + 72*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f9_18_7 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (36*k) (72*k+s) (28*k) (73821^k) A B D := by
  refine Sharp.common_of_sweep (x:=36) (y:=72) (z:=28) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (36*k) (72*k) (28*k) q = doubleCarry (28*k) (36*k) (72*k) q := by
    unfold doubleCarry
    rw [show 36*k + 72*k + 28*k = 28*k + 36*k + 72*k by ac_rfl,
      show 36*k/q + 72*k/q + 28*k/q = 28*k/q + 36*k/q + 72*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f18_7_9 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (72*k) (28*k+s) (36*k) (73821^k) A B D := by
  refine Sharp.common_of_sweep (x:=72) (y:=28) (z:=36) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (72*k) (28*k) (36*k) q = doubleCarry (28*k) (36*k) (72*k) q := by
    unfold doubleCarry
    rw [show 72*k + 28*k + 36*k = 28*k + 36*k + 72*k by ac_rfl,
      show 72*k/q + 28*k/q + 36*k/q = 28*k/q + 36*k/q + 72*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f18_9_7 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (72*k) (36*k+s) (28*k) (73821^k) A B D := by
  refine Sharp.common_of_sweep (x:=72) (y:=36) (z:=28) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (72*k) (36*k) (28*k) q = doubleCarry (28*k) (36*k) (72*k) q := by
    unfold doubleCarry
    rw [show 72*k + 36*k + 28*k = 28*k + 36*k + 72*k by ac_rfl,
      show 72*k/q + 36*k/q + 28*k/q = 28*k/q + 36*k/q + 72*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
