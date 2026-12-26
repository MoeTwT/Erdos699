module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (8, 11, 18)

The floor estimates use 360 rational frequencies and end at
106560. The coefficient bound applies at every index from 45045.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,10000004,65536⟩,
    ⟨1,3,9999999,103872⟩,
    ⟨11,74,9999990,180225⟩,
    ⟨18,185,9999990,220296⟩,
    ⟨1,13,10000003,242512⟩,
    ⟨18,259,9999990,252109⟩,
    ⟨11,185,9999990,266859⟩,
    ⟨2,37,9999990,275870⟩,
    ⟨1,23,10000009,296456⟩,
    ⟨11,259,9999990,298672⟩,
    ⟨3,74,9999990,303070⟩,
    ⟨11,296,10000064,311297⟩,
    ⟨4,111,9999990,314206⟩,
    ⟨1,30,9999990,321577⟩,
    ⟨9,296,10000064,330270⟩,
    ⟨18,629,9999842,336002⟩,
    ⟨1,37,9999990,341406⟩,
    ⟨11,444,10000212,349633⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨1,43,9999994,355615⟩,
    ⟨11,481,9999990,357201⟩,
    ⟨1,45,9999990,359914⟩,
    ⟨4,185,9999990,362504⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨18,851,10000101,364582⟩,
    ⟨1,49,10000018,367965⟩,
    ⟨1,53,9999987,375384⟩,
    ⟨1,55,9999990,378887⟩,
    ⟨1,59,10000028,385524⟩,
    ⟨11,666,9999990,387969⟩,
    ⟨1,63,9999990,391727⟩,
    ⟨11,703,10000175,393081⟩,
    ⟨4,259,19999980,394317⟩,
    ⟨1,67,10000018,397547⟩,
    ⟨6,407,9999990,398715⟩,
    ⟨1,73,9999978,405656⟩,
    ⟨1,76,10000004,409464⟩,
    ⟨1,77,9999990,410700⟩,
    ⟨1,78,9999990,411920⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨1,84,10000032,418926⟩,
    ⟨18,1517,10000064,419239⟩,
    ⟨18,1591,9999435,423742⟩,
    ⟨11,999,9999990,426305⟩,
    ⟨11,1036,10000508,429744⟩,
    ⟨1,96,10000032,431552⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨11,1073,10000360,433062⟩,
    ⟨11,1110,19999980,436267⟩,
    ⟨4,407,9999990,437052⟩,
    ⟨1,102,9999978,437284⟩,
    ⟨1,104,10000016,439120⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨9,962,9999990,441710⟩,
    ⟨18,1961,9999139,443511⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨8,925,10000175,449138⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨1,120,9999960,452649⟩,
    ⟨4,481,9999990,452846⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨18,2183,10000323,453651⟩,
    ⟨1,124,9999980,455750⟩,
    ⟨18,2257,10000767,456803⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,132,10000056,461661⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨1,137,10000041,465176⟩,
    ⟨11,1517,10000064,465801⟩,
    ⟨11,1554,9999990,468080⟩,
    ⟨11,1591,9999435,470305⟩,
    ⟨18,2627,10000989,471156⟩,
    ⟨1,148,19999980,472478⟩,
    ⟨1,151,9999975,474376⟩,
    ⟨1,156,10000068,477456⟩,
    ⟨1,157,9999958,478060⟩,
    ⟨8,1295,19999980,480951⟩,
    ⟨18,2923,9999583,481251⟩,
    ⟨2,333,9999990,483614⟩,
    ⟨1,168,10000032,484462⟩,
    ⟨1,170,10000080,485581⟩,
    ⟨11,1887,9999213,486437⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨11,1924,19999980,488273⟩,
    ⟨4,703,10000175,488726⟩,
    ⟨6,1073,10000360,490371⟩,
    ⟨9,1628,10000804,491451⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨18,3293,10000841,492520⟩,
    ⟨1,186,9999918,494086⟩,
    ⟨1,187,10000012,494593⟩,
    ⟨1,189,9999990,495599⟩,
    ⟨1,191,9999996,496594⟩,
    ⟨1,193,9999909,497579⟩,
    ⟨1,195,19999980,498553⟩,
    ⟨1,197,9999917,499518⟩,
    ⟨1,198,9999990,499997⟩,
    ⟨18,3589,9998954,500658⟩,
    ⟨1,203,9999983,502355⟩,
    ⟨9,1850,9999250,503538⟩,
    ⟨1,222,29999970,510814⟩,
    ⟨1,231,9999990,514572⟩,
    ⟨1,234,19999980,515792⟩,
    ⟨1,257,30000124,524656⟩,
    ⟨1,264,20000112,527197⟩,
    ⟨1,268,9999884,528619⟩,
    ⟨1,279,9573606,532422⟩,
    ⟨1,283,10426286,533768⟩,
    ⟨1,342,10000080,551672⟩,
    ⟨1,347,39573615,553044⟩,
    ⟨1,352,426272,554397⟩,
    ⟨1,357,30000138,555730⟩,
    ⟨1,366,9999852,558084⟩,
    ⟨1,371,30000173,559367⟩,
    ⟨1,403,10000042,567190⟩,
    ⟨1,408,10000080,568356⟩,
    ⟨1,425,9999825,572215⟩,
    ⟨1,431,10000062,573541⟩,
    ⟨1,437,30000050,574848⟩,
    ⟨1,455,9999990,578664⟩,
    ⟨1,461,10426437,579903⟩,
    ⟨1,474,9999978,582532⟩,
    ⟨1,494,30000126,586440⟩,
    ⟨1,521,10000074,591471⟩,
    ⟨1,550,10000100,596593⟩,
    ⟨1,558,10426230,597958⟩,
    ⟨1,566,9573890,599304⟩,
    ⟨1,573,19999992,600466⟩,
    ⟨1,589,6344708,603070⟩,
    ⟨1,605,13655455,605604⟩,
    ⟨1,614,19999822,607000⟩,
    ⟨1,639,9999711,610774⟩,
    ⟨1,648,39999744,612096⟩,
    ⟨1,657,12096027,613400⟩,
    ⟨1,675,13321125,615956⟩,
    ⟨1,703,10000175,619798⟩,
    ⟨1,742,19999868,624903⟩,
    ⟨1,773,10000301,628773⟩,
    ⟨1,783,24081948,629988⟩,
    ⟨1,827,30000252,635158⟩,
    ⟨1,861,29999823,638967⟩,
    ⟨1,897,43655196,642840⟩,
    ⟨1,947,34342008,647968⟩,
    ⟨1,960,3655680,649257⟩,
    ⟨1,973,29070321,650529⟩,
    ⟨1,987,9573900,651880⟩,
    ⟨1,1000,10129000,653117⟩,
    ⟨1,1056,39573600,658269⟩,
    ⟨1,1070,5957760,659514⟩,
    ⟨1,1161,14081769,667231⟩,
    ⟨1,1177,19999584,668526⟩,
    ⟨1,1193,19999452,669802⟩,
    ⟨1,1209,20000487,671062⟩,
    ⟨1,1260,3244500,674968⟩,
    ⟨1,1277,30000561,676236⟩,
    ⟨1,1312,5917120,678792⟩,
    ⟨1,1366,22116906,682606⟩,
    ⟨1,1404,24342552,685200⟩,
    ⟨1,1443,26083668,687790⟩,
    ⟨1,1482,4081428,690312⟩,
    ⟨1,1503,9999459,691642⟩,
    ⟨1,1544,25917584,694187⟩,
    ⟨1,1586,9999730,696724⟩,
    ⟨1,1608,18348888,698027⟩,
    ⟨1,1652,30000320,700579⟩,
    ⟨1,1698,38811186,703176⟩,
    ⟨1,1744,20000192,705703⟩,
    ⟨1,1768,9999808,706995⟩,
    ⟨1,1867,40000475,712147⟩,
    ⟨1,1892,9999220,713404⟩,
    ⟨1,1918,32427626,714695⟩,
    ⟨1,1971,7903710,717272⟩,
    ⟨1,2025,2002725,719828⟩,
    ⟨1,2081,71761204,722407⟩,
    ⟨1,2138,14283978,724962⟩,
    ⟨1,2168,10040008,726279⟩,
    ⟨1,2197,26102557,727536⟩,
    ⟨1,2258,50405334,730125⟩,
    ⟨1,2288,63693344,731373⟩,
    ⟨1,2320,15938400,732686⟩,
    ⟨1,2517,34508070,740392⟩,
    ⟨1,2551,23157978,741660⟩,
    ⟨1,2657,10000948,745510⟩,
    ⟨1,2693,95919274,746782⟩]

private def neg : List Rated := [
    ⟨18,37,9999990,68126⟩,
    ⟨11,37,9999990,114689⟩,
    ⟨1,6,10000002,169408⟩,
    ⟨4,37,9999990,210334⟩,
    ⟨11,148,10000064,245761⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,15,10000005,256041⟩,
    ⟨11,222,9999990,284097⟩,
    ⟨1,21,9999990,287854⟩,
    ⟨8,185,9999990,296968⟩,
    ⟨1,24,10000008,300480⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨1,27,9999990,311616⟩,
    ⟨8,259,9999990,328781⟩,
    ⟨1,33,9999990,330589⟩,
    ⟨11,370,9999990,332395⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨9,370,9999990,351368⟩,
    ⟨6,259,9999990,355981⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨11,518,19999980,364208⟩,
    ⟨3,148,10000064,368606⟩,
    ⟨11,555,9999990,370731⟩,
    ⟨1,51,9999978,371748⟩,
    ⟨1,52,10000016,373584⟩,
    ⟨2,111,9999990,379742⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨8,481,9999990,387310⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨1,64,10000000,393215⟩,
    ⟨1,65,9999990,394681⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨18,1295,9999990,404279⟩,
    ⟨1,74,29999970,406942⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨4,333,9999990,418078⟩,
    ⟨11,925,10000175,419029⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨11,962,19999980,422737⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨1,91,9999990,426494⟩,
    ⟨2,185,9999990,428040⟩,
    ⟨1,93,10000011,428550⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨1,98,10000018,433501⟩,
    ⟨18,1813,10000508,436092⟩,
    ⟨1,106,10000040,440920⟩,
    ⟨8,851,10000101,441254⟩,
    ⟨1,110,9999990,444423⟩,
    ⟨1,111,9999990,445278⟩,
    ⟨18,2035,9999990,447013⟩,
    ⟨11,1258,9999842,448101⟩,
    ⟨9,1036,10000508,448717⟩,
    ⟨11,1295,9999990,450842⟩,
    ⟨1,118,20000056,451060⟩,
    ⟨11,1332,10000656,453505⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨1,123,10000023,454984⟩,
    ⟨3,370,9999990,455240⟩,
    ⟨1,126,9999990,457263⟩,
    ⟨11,1406,9999472,458617⟩,
    ⟨1,129,9999951,459487⟩,
    ⟨2,259,9999990,459853⟩,
    ⟨11,1443,9999990,461073⟩,
    ⟨18,2405,9999990,462808⟩,
    ⟨1,134,10000018,463083⟩,
    ⟨8,1073,10000360,463171⟩,
    ⟨1,141,10000002,467897⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨8,1147,9999546,469476⟩,
    ⟨1,146,19999956,471192⟩,
    ⟨6,925,10000175,476338⟩,
    ⟨1,159,19999974,479257⟩,
    ⟨11,1776,10000656,480705⟩,
    ⟨9,1480,10000360,482440⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨1,169,10000068,485024⟩,
    ⟨8,1369,10000545,486205⟩,
    ⟨1,172,10000080,486687⟩,
    ⟨18,3145,19999055,488172⟩,
    ⟨1,177,19999938,489396⟩,
    ⟨11,1998,9999990,491841⟩,
    ⟨1,183,10000035,492548⟩,
    ⟨1,185,9999990,493576⟩,
    ⟨18,3367,9999990,494621⟩,
    ⟨11,2072,9999472,495280⟩,
    ⟨9,1702,9999250,495654⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨4,777,19999980,498189⟩,
    ⟨11,2146,20000720,498598⟩,
    ⟨3,592,10000064,499678⟩,
    ⟨1,200,10000000,500947⟩,
    ⟨1,201,9999951,501419⟩,
    ⟨1,202,10000010,501888⟩,
    ⟨2,407,19999980,502588⟩,
    ⟨1,206,10000064,503742⟩,
    ⟨1,210,9999990,505560⟩,
    ⟨1,213,9999924,506901⟩,
    ⟨1,219,19999956,509528⟩,
    ⟨1,237,9999978,516996⟩,
    ⟨1,241,10000054,518579⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,254,9999980,523546⟩,
    ⟨1,275,10000100,531057⟩,
    ⟨1,295,16344475,537694⟩,
    ⟨1,299,13655629,538968⟩,
    ⟨1,303,20000121,540224⟩,
    ⟨1,316,10000136,544196⟩,
    ⟨1,320,10000000,545385⟩,
    ⟨1,324,19999872,546560⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,338,10000068,550560⟩,
    ⟨1,361,20000122,556784⟩,
    ⟨1,382,35918314,562130⟩,
    ⟨1,387,4081689,563359⟩,
    ⟨1,414,10000170,569736⟩,
    ⟨1,420,10000200,571096⟩,
    ⟨1,443,9999839,576137⟩,
    ⟨1,449,19999807,577409⟩,
    ⟨1,468,24342084,581328⟩,
    ⟨1,481,16084159,583918⟩,
    ⟨1,487,20000116,585090⟩,
    ⟨1,514,20000254,590192⟩,
    ⟨1,528,20000112,592733⟩,
    ⟨1,536,29999920,594155⟩,
    ⟨1,543,19999776,595382⟩,
    ⟨1,597,9999750,604345⟩,
    ⟨1,630,9999990,609432⟩,
    ⟨1,666,9999990,614686⟩,
    ⟨1,684,30000240,617208⟩,
    ⟨1,693,34990956,618444⟩,
    ⟨1,712,10426528,621001⟩,
    ⟨1,722,9999700,622320⟩,
    ⟨1,732,9999852,623620⟩,
    ⟨1,762,34081974,627418⟩,
    ⟨1,794,9999636,631307⟩,
    ⟨1,838,40000254,636407⟩,
    ⟨1,850,19999650,637751⟩,
    ⟨1,873,29999772,640276⟩,
    ⟨1,885,3655935,641566⟩,
    ⟨1,922,20425988,645439⟩,
    ⟨1,934,10000338,646661⟩,
    ⟨1,1014,9573174,654432⟩,
    ⟨1,1028,10000384,655728⟩,
    ⟨1,1042,26344886,657007⟩,
    ⟨1,1085,25957540,660830⟩,
    ⟨1,1130,46048630,664673⟩,
    ⟨1,1145,8033320,665919⟩,
    ⟨1,1226,10000482,672382⟩,
    ⟨1,1243,23244100,673684⟩,
    ⟨1,1294,48013870,677486⟩,
    ⟨1,1330,20000540,680080⟩,
    ⟨1,1348,25438108,681351⟩,
    ⟨1,1385,14582665,683912⟩,
    ⟨1,1423,10426321,686471⟩,
    ⟨1,1565,32634945,695464⟩,
    ⟨1,1630,16529830,699312⟩,
    ⟨1,1721,73283622,704448⟩,
    ⟨1,1792,44712192,708270⟩,
    ⟨1,1842,25100934,710872⟩,
    ⟨1,1945,68644885,716017⟩,
    ⟨1,1998,15878106,718559⟩,
    ⟨1,2109,59998941,723671⟩,
    ⟨1,2227,45430800,728818⟩,
    ⟨1,2351,37329178,733941⟩,
    ⟨1,2384,26848608,735259⟩,
    ⟨1,2449,63470733,737802⟩,
    ⟨1,2483,14622387,739106⟩,
    ⟨1,2586,30000186,742949⟩,
    ⟨1,2730,53136720,748072⟩]

private def tail : List Tail := ⟨6660,2749294898⟩ :: [
    ⟨2,4170⟩,
    ⟨1855,24896057⟩,
    ⟨2919,50461717⟩,
    ⟨6660,207074716⟩]

private def early : List Tail := [
    ⟨2,4170⟩,
    ⟨1855,24896057⟩,
    ⟨2919,50461717⟩,
    ⟨6660,207074716⟩]
private def late : List Tail := [
    ⟨11540,92915209⟩,
    ⟨18864,165176610⟩,
    ⟨73240,224524238⟩,
    ⟨106560,1984242181⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨37,18⟩,
    ⟨37,11⟩,
    ⟨37,8⟩]

private theorem posPiece0 : Sharp.ratedOK 111 45045 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 111 45045 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 111 45045 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 111 45045 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 111 45045 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 111 45045 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 111 10000000 1084 45045 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 24 33 54 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 28368910 2816973959 3589 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 24 33 54 10000000 37 1 1 0 6661 2816973959 25 3589 = true := by
  decide +kernel

private theorem win37_18_0 :
    Fast6.window (raw pos) (raw neg) tail 24 33 54 10000000 44 37 18 0 3241 2816973959 28 3589 = true := by
  decide +kernel

private theorem win37_11_0 :
    Fast6.window (raw pos) (raw neg) tail 24 33 54 10000000 43 37 11 0 1981 2816973959 27 3589 = true := by
  decide +kernel

private theorem win37_8_0 :
    Fast6.window (raw pos) (raw neg) tail 24 33 54 10000000 41 37 8 0 1441 2816973959 26 3589 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 24 33 54 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win37_18_0)
      (Packed.cons (Fast6.window_sound rates win37_11_0)
      (Packed.cons (Fast6.window_sound rates win37_8_0)
      Packed.nil))))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate2 :
    Bands.exactRates ((raw neg).take 2) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) 20531080 2797469461 3589 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) (early ++ late)
      (((raw neg).take 2).map Term.w).sum 37 4 1665 3330 20531080 2797469461 24 3589 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6660 13320 :=
  (Bands.prune (j:=2) (k:=2) (s:=1665) (t:=3330) (u:=4)
      (by decide) (l:=6660) (h:=13320) rfl rfl posRate2 negRate2
      (Fast6.endpoints rates0 band0_0))

private theorem negRate3 :
    Bands.exactRates ((raw neg).take 3) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) 20035575 2796973956 3589 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 38 6 2220 4440 20035575 2796973956 24 3589 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 13320 26640 :=
  (Bands.prune (j:=2) (k:=3) (s:=2220) (t:=4440) (u:=6)
      (by decide) (l:=13320) (h:=26640) rfl rfl posRate2 negRate3
      (Fast6.endpoints rates1 band1_0))

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) 20035575 2796973956 3589 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 40 6 4440 8880 20035575 2796973956 25 3589 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 26640 53280 :=
  (Bands.prune (j:=2) (k:=3) (s:=4440) (t:=8880) (u:=6)
      (by decide) (l:=26640) (h:=53280) rfl rfl posRate2 negRate3
      (Fast6.endpoints rates2 band2_0))

private theorem posRate3 :
    Bands.exactRates ((raw pos).take 3) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 3 4)
      (Bands.reduced (raw neg) (raw pos) 4 3) 18549090 2786973966 3589 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 3 4)
      (Bands.reduced (raw neg) (raw pos) 4 3) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 42 10 5328 10656 18549090 2786973966 26 3589 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 53280 106560 :=
  (Bands.prune (j:=3) (k:=4) (s:=5328) (t:=10656) (u:=10)
      (by decide) (l:=53280) (h:=106560) rfl rfl posRate3 negRate4
      (Fast6.endpoints rates3 band3_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 6660 106560 :=
  (Bands.join
      (Bands.join
      segment0
      segment1)
      (Bands.join
      segment2
      segment3))

theorem f8_11_18 {k s : ℕ} (hk : 45045 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (24*k) (33*k+s) (54*k) (1084^k) A B D := by
  refine Sharp.common_of_sweep (x:=24) (y:=33) (z:=54) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f8_18_11 {k s : ℕ} (hk : 45045 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (24*k) (54*k+s) (33*k) (1084^k) A B D := by
  refine Sharp.common_of_sweep (x:=24) (y:=54) (z:=33) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (24*k) (54*k) (33*k) q = doubleCarry (24*k) (33*k) (54*k) q := by
    unfold doubleCarry
    rw [show 24*k + 54*k + 33*k = 24*k + 33*k + 54*k by ac_rfl,
      show 24*k/q + 54*k/q + 33*k/q = 24*k/q + 33*k/q + 54*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f11_8_18 {k s : ℕ} (hk : 45045 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (33*k) (24*k+s) (54*k) (1084^k) A B D := by
  refine Sharp.common_of_sweep (x:=33) (y:=24) (z:=54) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (33*k) (24*k) (54*k) q = doubleCarry (24*k) (33*k) (54*k) q := by
    unfold doubleCarry
    rw [show 33*k + 24*k + 54*k = 24*k + 33*k + 54*k by ac_rfl,
      show 33*k/q + 24*k/q + 54*k/q = 24*k/q + 33*k/q + 54*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f11_18_8 {k s : ℕ} (hk : 45045 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (33*k) (54*k+s) (24*k) (1084^k) A B D := by
  refine Sharp.common_of_sweep (x:=33) (y:=54) (z:=24) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (33*k) (54*k) (24*k) q = doubleCarry (24*k) (33*k) (54*k) q := by
    unfold doubleCarry
    rw [show 33*k + 54*k + 24*k = 24*k + 33*k + 54*k by ac_rfl,
      show 33*k/q + 54*k/q + 24*k/q = 24*k/q + 33*k/q + 54*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f18_8_11 {k s : ℕ} (hk : 45045 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (54*k) (24*k+s) (33*k) (1084^k) A B D := by
  refine Sharp.common_of_sweep (x:=54) (y:=24) (z:=33) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (54*k) (24*k) (33*k) q = doubleCarry (24*k) (33*k) (54*k) q := by
    unfold doubleCarry
    rw [show 54*k + 24*k + 33*k = 24*k + 33*k + 54*k by ac_rfl,
      show 54*k/q + 24*k/q + 33*k/q = 24*k/q + 33*k/q + 54*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f18_11_8 {k s : ℕ} (hk : 45045 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (54*k) (33*k+s) (24*k) (1084^k) A B D := by
  refine Sharp.common_of_sweep (x:=54) (y:=33) (z:=24) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (54*k) (33*k) (24*k) q = doubleCarry (24*k) (33*k) (54*k) q := by
    unfold doubleCarry
    rw [show 54*k + 33*k + 24*k = 24*k + 33*k + 54*k by ac_rfl,
      show 54*k/q + 33*k/q + 24*k/q = 24*k/q + 33*k/q + 54*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
