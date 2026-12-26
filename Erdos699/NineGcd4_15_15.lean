module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (4, 15, 15)

The floor estimates use 292 rational frequencies and end at
97920. The coefficient bound applies at every index from 36764.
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
    ⟨1,9,9999999,207744⟩,
    ⟨1,11,10000001,226717⟩,
    ⟨1,13,10000003,242512⟩,
    ⟨1,15,10000005,256041⟩,
    ⟨1,17,9999995,267875⟩,
    ⟨1,20,10000000,283241⟩,
    ⟨1,24,10000008,300480⟩,
    ⟨2,51,9999978,306212⟩,
    ⟨1,29,10000012,318372⟩,
    ⟨1,31,10000011,324678⟩,
    ⟨1,36,10000008,338816⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨1,43,9999994,355615⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨1,49,10000018,367965⟩,
    ⟨1,52,10000016,373584⟩,
    ⟨1,56,9999976,380590⟩,
    ⟨2,119,10000046,386322⟩,
    ⟨1,61,9999974,388676⟩,
    ⟨1,67,10000018,397547⟩,
    ⟨1,70,19999980,401688⟩,
    ⟨1,78,9999990,411920⟩,
    ⟨1,79,9999978,413124⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨1,88,9999968,423325⟩,
    ⟨1,90,19999980,425450⟩,
    ⟨1,92,10000032,427528⟩,
    ⟨2,187,10000012,429057⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨1,101,10000010,436352⟩,
    ⟨1,110,19999980,444423⟩,
    ⟨1,111,9999990,445278⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨1,124,9999980,455750⟩,
    ⟨1,130,9999990,460217⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,132,19999980,461661⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨1,138,10000032,465864⟩,
    ⟨1,144,9999936,469888⟩,
    ⟨1,149,9999986,473115⟩,
    ⟨1,150,10000050,473747⟩,
    ⟨1,151,9999975,474376⟩,
    ⟨1,154,9999990,476236⟩,
    ⟨1,156,10000068,477456⟩,
    ⟨1,160,10000000,479849⟩,
    ⟨2,323,10000080,480732⟩,
    ⟨1,163,10000050,481606⟩,
    ⟨1,167,9999960,483898⟩,
    ⟨1,170,10000080,485581⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨1,176,9999968,488861⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,19999980,492030⟩,
    ⟨1,185,9999990,493576⟩,
    ⟨1,186,9999918,494086⟩,
    ⟨1,188,9999908,495097⟩,
    ⟨1,192,9999936,497088⟩,
    ⟨2,391,9999825,498796⟩,
    ⟨1,197,9999917,499518⟩,
    ⟨1,198,9999990,499997⟩,
    ⟨1,199,9999949,500473⟩,
    ⟨1,204,10000080,502820⟩,
    ⟨1,208,10000016,504656⟩,
    ⟨1,228,19999932,513336⟩,
    ⟨1,231,9999990,514572⟩,
    ⟨1,234,9999990,515792⟩,
    ⟨1,241,20000108,518579⟩,
    ⟨1,268,9999884,528619⟩,
    ⟨1,272,19999888,530019⟩,
    ⟨1,275,10000100,531057⟩,
    ⟨1,283,10000088,533768⟩,
    ⟨1,287,19999882,535095⟩,
    ⟨1,307,20000129,541464⟩,
    ⟨1,311,20000099,542688⟩,
    ⟨1,324,3630744,546560⟩,
    ⟨1,352,9999968,554397⟩,
    ⟨1,357,19999854,555730⟩,
    ⟨1,376,19999816,560633⟩,
    ⟨1,403,20000084,567190⟩,
    ⟨1,414,10000170,569736⟩,
    ⟨1,420,10000200,571096⟩,
    ⟨1,431,20000124,573541⟩,
    ⟨1,437,11040368,574848⟩,
    ⟨1,443,18959514,576137⟩,
    ⟨1,494,20000084,586440⟩,
    ⟨1,501,11677308,587770⟩,
    ⟨1,507,28322541,588896⟩,
    ⟨1,514,20000254,590192⟩,
    ⟨1,521,10000074,591471⟩,
    ⟨1,558,29999754,597958⟩,
    ⟨1,573,11210172,600466⟩,
    ⟨1,581,4840892,601777⟩,
    ⟨1,589,10000042,603070⟩,
    ⟨1,597,13948905,604345⟩,
    ⟨1,605,29066015,605604⟩,
    ⟨1,657,13779261,613400⟩,
    ⟨1,666,6221106,614686⟩,
    ⟨1,675,10000125,615956⟩,
    ⟨1,684,20000160,617208⟩,
    ⟨1,742,2420404,624903⟩,
    ⟨1,752,11040112,626169⟩,
    ⟨1,783,8959869,629988⟩,
    ⟨1,816,10000080,633892⟩,
    ⟨1,827,7261060,635158⟩,
    ⟨1,838,32738984,636407⟩,
    ⟨1,850,29999900,637751⟩,
    ⟨1,861,6199200,638967⟩,
    ⟨1,897,318435,642840⟩,
    ⟨1,947,40000333,647968⟩,
    ⟨1,960,3630720,649257⟩,
    ⟨1,973,6369258,650529⟩,
    ⟨1,1000,8323000,653117⟩,
    ⟨1,1014,2611050,654432⟩,
    ⟨1,1028,19066316,655728⟩,
    ⟨1,1070,3843440,659514⟩,
    ⟨1,1085,30000250,660830⟩,
    ⟨1,1100,40000400,662129⟩,
    ⟨1,1161,30000240,667231⟩,
    ⟨1,1177,14840793,668526⟩,
    ⟨1,1226,19065526,672382⟩,
    ⟨1,1260,26369280,674968⟩,
    ⟨1,1277,39999471,676236⟩,
    ⟨1,1294,23631028,677486⟩,
    ⟨1,1366,37834102,682606⟩,
    ⟨1,1404,3630744,685200⟩,
    ⟨1,1443,6050499,687790⟩,
    ⟨1,1482,43948710,690312⟩,
    ⟨1,1586,31252130,696724⟩,
    ⟨1,1608,13418760,698027⟩,
    ⟨1,1652,32739336,700579⟩,
    ⟨1,1675,2420375,701886⟩,
    ⟨1,1744,10509344,705703⟩,
    ⟨1,1792,6051584,708270⟩,
    ⟨1,1817,10614914,709580⟩,
    ⟨1,1842,32356572,710872⟩,
    ⟨1,1867,9999652,712147⟩,
    ⟨1,1945,24841540,716017⟩,
    ⟨1,2025,13122000,719828⟩,
    ⟨1,2081,33312648,722407⟩,
    ⟨1,2138,6157440,724962⟩,
    ⟨1,2197,12419641,727536⟩,
    ⟨1,2288,49553504,731373⟩,
    ⟨1,2320,42590560,732686⟩,
    ⟨1,2351,11635099,733941⟩,
    ⟨1,2384,25010544,735259⟩,
    ⟨1,2483,70869786,739106⟩,
    ⟨1,2621,9278340,744220⟩,
    ⟨1,2657,1041544,745510⟩,
    ⟨1,2693,123460585,746782⟩]

private def neg : List Rated := [
    ⟨15,34,10000012,77369⟩,
    ⟨2,17,9999995,202339⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨1,12,9999996,234944⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,16,10000000,262144⟩,
    ⟨1,18,10000008,273280⟩,
    ⟨1,22,9999990,292253⟩,
    ⟨1,26,20000006,308048⟩,
    ⟨1,30,9999990,321577⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨1,45,9999990,359914⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨1,51,9999978,371748⟩,
    ⟨1,55,9999990,378887⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨1,62,20000022,390214⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨1,75,9999975,408211⟩,
    ⟨2,153,9999927,410084⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨1,87,10000041,422244⟩,
    ⟨1,91,9999990,426494⟩,
    ⟨1,93,10000011,428550⟩,
    ⟨1,94,20000004,429561⟩,
    ⟨1,98,10000018,433501⟩,
    ⟨1,99,9999990,434461⟩,
    ⟨1,100,10000000,435411⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨1,116,10000012,449444⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨1,134,20000036,463083⟩,
    ⟨1,140,10000060,467224⟩,
    ⟨1,141,10000002,467897⟩,
    ⟨1,143,19999980,469229⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨1,148,10000064,472478⟩,
    ⟨1,152,9999928,475000⟩,
    ⟨1,155,9999980,476848⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,162,9999936,481024⟩,
    ⟨1,166,20000012,483330⟩,
    ⟨1,168,20000064,484462⟩,
    ⟨1,171,10000080,486136⟩,
    ⟨2,357,19999854,490194⟩,
    ⟨1,180,19999980,490986⟩,
    ⟨1,184,10000032,493064⟩,
    ⟨1,187,20000024,494593⟩,
    ⟨1,189,9999990,495599⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨1,195,9999990,498553⟩,
    ⟨1,202,20000020,501888⟩,
    ⟨1,207,9999963,504200⟩,
    ⟨1,209,10000023,505109⟩,
    ⟨1,216,20000088,508224⟩,
    ⟨1,219,9999978,509528⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,254,19999960,523546⟩,
    ⟨1,257,10000127,524656⟩,
    ⟨1,261,9999954,526116⟩,
    ⟨1,264,10000056,527197⟩,
    ⟨1,279,39999951,532422⟩,
    ⟨1,291,6051054,536403⟩,
    ⟨1,295,3949165,537694⟩,
    ⟨1,299,10000055,538968⟩,
    ⟨1,320,13630720,545385⟩,
    ⟨1,333,19999980,549150⟩,
    ⟨1,338,10000068,550560⟩,
    ⟨1,342,10000080,551672⟩,
    ⟨1,387,20000160,563359⟩,
    ⟨1,392,19999840,564573⟩,
    ⟨1,397,20000066,565771⟩,
    ⟨1,408,10000080,568356⟩,
    ⟨1,425,9999825,572215⟩,
    ⟨1,449,10000128,577409⟩,
    ⟨1,455,9999990,578664⟩,
    ⟨1,461,10000012,579903⟩,
    ⟨1,468,10000224,581328⟩,
    ⟨1,481,29999970,583918⟩,
    ⟨1,528,9999792,592733⟩,
    ⟨1,536,10000152,594155⟩,
    ⟨1,543,30000207,595382⟩,
    ⟨1,550,60000050,596593⟩,
    ⟨1,614,9065710,607000⟩,
    ⟨1,622,19999788,608224⟩,
    ⟨1,630,26369280,609432⟩,
    ⟨1,648,3630744,612096⟩,
    ⟨1,693,9999990,618444⟩,
    ⟨1,722,20000122,622320⟩,
    ⟨1,732,2420724,623620⟩,
    ⟨1,762,1040130,627418⟩,
    ⟨1,773,8959843,628773⟩,
    ⟨1,794,29999702,631307⟩,
    ⟨1,873,37175832,640276⟩,
    ⟨1,885,6050745,641566⟩,
    ⟨1,909,43291125,644096⟩,
    ⟨1,922,20000024,645439⟩,
    ⟨1,987,19999581,651880⟩,
    ⟨1,1042,20000148,657007⟩,
    ⟨1,1056,3842784,658269⟩,
    ⟨1,1115,5159105,663409⟩,
    ⟨1,1130,24840790,664673⟩,
    ⟨1,1145,41209695,665919⟩,
    ⟨1,1193,43948927,669802⟩,
    ⟨1,1209,18747963,671062⟩,
    ⟨1,1243,49999675,673684⟩,
    ⟨1,1312,10869920,678792⟩,
    ⟨1,1330,20000540,680080⟩,
    ⟨1,1348,36963508,681351⟩,
    ⟨1,1385,13631170,683912⟩,
    ⟨1,1462,17579088,689027⟩,
    ⟨1,1503,43460748,691642⟩,
    ⟨1,1630,23630110,699312⟩,
    ⟨1,1698,20021118,703176⟩,
    ⟨1,1721,32547552,704448⟩,
    ⟨1,1768,22122984,706995⟩,
    ⟨1,1892,13629968,713404⟩,
    ⟨1,1918,3651872,714695⟩,
    ⟨1,1971,33778998,717272⟩,
    ⟨1,2053,20211785,721126⟩,
    ⟨1,2109,55222056,723671⟩,
    ⟨1,2168,13248648,726279⟩,
    ⟨1,2227,12589231,728818⟩,
    ⟨1,2258,26199574,730125⟩,
    ⟨1,2416,76688672,736520⟩,
    ⟨1,2449,2419612,737802⟩,
    ⟨1,2517,21062256,740392⟩,
    ⟨1,2551,48874609,741660⟩,
    ⟨1,2586,69829758,742949⟩]

private def tail : List Tail := ⟨6120,2307617904⟩ :: [
    ⟨2122,10804137⟩,
    ⟨2567,27496130⟩,
    ⟨3015,27578889⟩,
    ⟨5797,5539865⟩]

private def early : List Tail := [
    ⟨2122,10804137⟩,
    ⟨2567,27496130⟩,
    ⟨3015,27578889⟩,
    ⟨5797,5539865⟩]
private def late : List Tail := [
    ⟨6135,67168312⟩,
    ⟨6654,86827660⟩,
    ⟨9279,59227821⟩,
    ⟨11778,83568917⟩,
    ⟨16554,80124317⟩,
    ⟨33108,127540022⟩,
    ⟨62688,55772221⟩,
    ⟨97920,1675969613⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨34,15⟩,
    ⟨17,2⟩]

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

private theorem upper : Sharp.budget pos neg (early ++ late) 136 10000000 14838053 36764 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 16 60 60 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 19246506 2363506507 2693 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 16 60 60 10000000 36 1 1 0 6121 2363506507 24 2693 = true := by
  decide +kernel

private theorem win34_15_0 :
    Fast6.window (raw pos) (raw neg) tail 16 60 60 10000000 43 34 15 0 2701 2363506507 27 2693 = true := by
  decide +kernel

private theorem win17_2_0 :
    Fast6.window (raw pos) (raw neg) tail 16 60 60 10000000 35 17 2 0 721 2363506507 22 2693 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 16 60 60 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win34_15_0)
      (Packed.cons (Fast6.window_sound rates win17_2_0)
      Packed.nil)))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 14834736 2354094737 2693 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 37 3 2040 4080 14834736 2354094737 24 2693 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6120 12240 :=
  (Bands.prune (j:=1) (k:=1) (s:=2040) (t:=4080) (u:=3)
      (by decide) (l:=6120) (h:=12240) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates0 band0_0))

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 14834736 2354094737 2693 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 38 6 2040 4080 14834736 2354094737 24 2693 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 12240 24480 :=
  (Bands.prune (j:=1) (k:=1) (s:=2040) (t:=4080) (u:=6)
      (by decide) (l:=12240) (h:=24480) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem posRate3 :
    Bands.exactRates ((raw pos).take 3) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 3 4)
      (Bands.reduced (raw neg) (raw pos) 4 3) 12226304 2333506507 2693 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 3 4)
      (Bands.reduced (raw neg) (raw pos) 4 3) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 39 12 2040 4080 12226304 2333506507 24 2693 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 24480 48960 :=
  (Bands.prune (j:=3) (k:=4) (s:=2040) (t:=4080) (u:=12)
      (by decide) (l:=24480) (h:=48960) rfl rfl posRate3 negRate4
      (Fast6.endpoints rates2 band2_0))

private theorem posRate8 :
    Bands.exactRates ((raw pos).take 8) = true := by
  decide +kernel

private theorem negRate8 :
    Bands.exactRates ((raw neg).take 8) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 8 8)
      (Bands.reduced (raw neg) (raw pos) 8 8) 9475546 2283696538 2693 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 8 8)
      (Bands.reduced (raw neg) (raw pos) 8 8) (early ++ late)
      (((raw neg).take 8).map Term.w).sum 40 24 2040 4080 9475546 2283696538 24 2693 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 48960 97920 :=
  (Bands.prune (j:=8) (k:=8) (s:=2040) (t:=4080) (u:=24)
      (by decide) (l:=48960) (h:=97920) rfl rfl posRate8 negRate8
      (Fast6.endpoints rates3 band3_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6120 97920 :=
  (Bands.join
      (Bands.join
      segment0
      segment1)
      (Bands.join
      segment2
      segment3))

theorem f4_15_15 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (16*k) (60*k+s) (60*k) (14838053^k) A B D := by
  refine Sharp.common_of_sweep (x:=16) (y:=60) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f15_4_15 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (16*k+s) (60*k) (14838053^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=16) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (16*k) (60*k) q = doubleCarry (16*k) (60*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 16*k + 60*k = 16*k + 60*k + 60*k by ac_rfl,
      show 60*k/q + 16*k/q + 60*k/q = 16*k/q + 60*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f15_15_4 {k s : ℕ} (hk : 36764 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (60*k+s) (16*k) (14838053^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=60) (z:=16) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (60*k) (16*k) q = doubleCarry (16*k) (60*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 60*k + 16*k = 16*k + 60*k + 60*k by ac_rfl,
      show 60*k/q + 60*k/q + 16*k/q = 16*k/q + 60*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
