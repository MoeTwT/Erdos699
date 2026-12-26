module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (7, 10, 14)

The floor estimates use 338 rational frequencies and end at
238080. The coefficient bound applies at every index from 40322.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,10000062,65536⟩,
    ⟨1,3,9999999,103872⟩,
    ⟨14,93,10000011,179031⟩,
    ⟨10,93,10000011,210844⟩,
    ⟨1,11,10000001,226717⟩,
    ⟨1,13,10000003,242512⟩,
    ⟨2,31,10000011,259142⟩,
    ⟨1,17,9999995,267875⟩,
    ⟨5,124,9999980,303580⟩,
    ⟨14,403,10000042,317671⟩,
    ⟨1,30,9999990,321577⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨1,37,9999990,341406⟩,
    ⟨14,527,9999825,343035⟩,
    ⟨10,403,10000042,349484⟩,
    ⟨1,42,9999990,353390⟩,
    ⟨1,43,9999994,355615⟩,
    ⟨1,48,9999984,366016⟩,
    ⟨14,713,9999825,371615⟩,
    ⟨1,53,9999987,375384⟩,
    ⟨10,589,10000042,385364⟩,
    ⟨1,61,9999974,388676⟩,
    ⟨1,64,10000000,393215⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨7,465,9999825,396737⟩,
    ⟨14,961,10000166,399837⟩,
    ⟨1,70,9999990,401688⟩,
    ⟨10,713,9999825,403428⟩,
    ⟨1,73,9999978,405656⟩,
    ⟨1,79,9999978,413124⟩,
    ⟨1,80,10000000,414313⟩,
    ⟨14,1147,9999546,416566⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨5,434,9999794,422027⟩,
    ⟨10,899,9999577,425344⟩,
    ⟨14,1271,10000228,426271⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨1,99,9999990,434461⟩,
    ⟨14,1395,9999360,435073⟩,
    ⟨1,101,10000010,436352⟩,
    ⟨1,102,9999978,437284⟩,
    ⟨1,108,10000044,442688⟩,
    ⟨1,110,9999990,444423⟩,
    ⟨5,558,9999918,445788⟩,
    ⟨1,112,10000032,446126⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨1,117,9999990,450256⟩,
    ⟨14,1705,9999825,454046⟩,
    ⟨1,126,9999990,457263⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨1,130,9999990,460217⟩,
    ⟨14,1829,9999143,460684⟩,
    ⟨10,1333,10000166,462588⟩,
    ⟨1,135,9999990,463786⟩,
    ⟨1,137,10000041,465176⟩,
    ⟨1,139,9999938,466546⟩,
    ⟨1,145,10000070,470542⟩,
    ⟨7,1023,9999825,471284⟩,
    ⟨5,744,10000104,472988⟩,
    ⟨10,1519,9999577,474937⟩,
    ⟨1,153,9999927,475620⟩,
    ⟨1,154,9999990,476236⟩,
    ⟨1,157,9999958,478060⟩,
    ⟨1,161,10000032,480438⟩,
    ⟨14,2263,10000197,480815⟩,
    ⟨1,163,10000050,481606⟩,
    ⟨10,1643,9999298,482357⟩,
    ⟨1,167,9999960,483898⟩,
    ⟨1,170,19999990,485581⟩,
    ⟨7,1209,20000487,487079⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨14,2449,9999267,488283⟩,
    ⟨1,176,9999968,488861⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,180,10000080,490986⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨10,1829,9999143,492497⟩,
    ⟨14,2573,10001251,492953⟩,
    ⟨1,186,20000022,494086⟩,
    ⟨1,188,9999908,495097⟩,
    ⟨1,189,9999990,495599⟩,
    ⟨1,190,10000080,496098⟩,
    ⟨10,1953,9999360,498699⟩,
    ⟨1,197,9999917,499518⟩,
    ⟨1,199,9999949,500473⟩,
    ⟨1,203,9999983,502355⟩,
    ⟨1,207,19999926,504200⟩,
    ⟨1,208,10000016,504656⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,225,20000025,512083⟩,
    ⟨1,228,10000080,513336⟩,
    ⟨1,234,29999970,515792⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,251,16384025,522423⟩,
    ⟨1,257,10000127,524656⟩,
    ⟨1,261,15739344,526116⟩,
    ⟨1,279,20000115,532422⟩,
    ⟨1,287,9999941,535095⟩,
    ⟨1,307,4260853,541464⟩,
    ⟨1,311,20000099,542688⟩,
    ⟨1,316,5739192,544196⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,366,29999922,558084⟩,
    ⟨1,371,7014868,559367⟩,
    ⟨1,376,8320128,560633⟩,
    ⟨1,387,15265215,563359⟩,
    ⟨1,403,10000042,567190⟩,
    ⟨1,420,39999960,571096⟩,
    ⟨1,425,20000075,572215⟩,
    ⟨1,431,30000186,573541⟩,
    ⟨1,437,18256549,574848⟩,
    ⟨1,443,5739065,576137⟩,
    ⟨1,461,2348795,579903⟩,
    ⟨1,494,30000126,586440⟩,
    ⟨1,507,16384212,588896⟩,
    ⟨1,521,14260812,591471⟩,
    ⟨1,536,10000152,594155⟩,
    ⟨1,550,10000100,596593⟩,
    ⟨1,589,10000042,603070⟩,
    ⟨1,605,69999710,605604⟩,
    ⟨1,639,53621046,610774⟩,
    ⟨1,648,9999936,612096⟩,
    ⟨1,657,10000197,613400⟩,
    ⟨1,712,10000040,621001⟩,
    ⟨1,742,52984736,624903⟩,
    ⟨1,752,5295584,626169⟩,
    ⟨1,773,10000301,628773⟩,
    ⟨1,794,20000066,631307⟩,
    ⟨1,816,10000080,633892⟩,
    ⟨1,827,30000252,635158⟩,
    ⟨1,850,4498200,637751⟩,
    ⟨1,885,6384390,641566⟩,
    ⟨1,897,20600502,642840⟩,
    ⟨1,960,49999680,649257⟩,
    ⟨1,973,60000045,650529⟩,
    ⟨1,1000,7966000,653117⟩,
    ⟨1,1028,30000124,655728⟩,
    ⟨1,1056,10000320,658269⟩,
    ⟨1,1100,20000200,662129⟩,
    ⟨1,1145,16910505,665919⟩,
    ⟨1,1177,19999584,668526⟩,
    ⟨1,1226,25738644,672382⟩,
    ⟨1,1243,5295180,673684⟩,
    ⟨1,1348,8024644,681351⟩,
    ⟨1,1366,73620570,682606⟩,
    ⟨1,1423,40000530,686471⟩,
    ⟨1,1443,39999960,687790⟩,
    ⟨1,1462,40000320,689027⟩,
    ⟨1,1503,2911311,691642⟩,
    ⟨1,1586,38925198,696724⟩,
    ⟨1,1608,27651168,698027⟩,
    ⟨1,1675,29999250,701886⟩,
    ⟨1,1721,5607018,704448⟩,
    ⟨1,1744,31463504,705703⟩,
    ⟨1,1817,8005702,709580⟩,
    ⟨1,1867,3360600,712147⟩,
    ⟨1,1918,1240946,714695⟩,
    ⟨1,1998,2557440,718559⟩,
    ⟨1,2025,4655475,719828⟩,
    ⟨1,2053,6473109,721126⟩,
    ⟨1,2138,8913322,724962⟩,
    ⟨1,2197,10000744,727536⟩,
    ⟨1,2288,42488160,731373⟩,
    ⟨1,2320,18251440,732686⟩,
    ⟨1,2449,16807487,737802⟩,
    ⟨1,2483,28244125,739106⟩,
    ⟨1,2517,30991821,740392⟩,
    ⟨1,2657,47876483,745510⟩,
    ⟨1,2693,9999109,746782⟩]

private def neg : List Rated := [
    ⟨14,31,10000011,75159⟩,
    ⟨10,31,10000011,106972⟩,
    ⟨1,6,10000002,169408⟩,
    ⟨1,9,9999999,207744⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨7,93,10000011,244567⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,16,10000000,262144⟩,
    ⟨1,22,9999990,292253⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨1,33,9999990,330589⟩,
    ⟨14,465,9999825,331201⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨5,186,9999918,341916⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨2,93,20000022,363014⟩,
    ⟨1,51,20000007,371748⟩,
    ⟨7,403,10000042,383207⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨1,60,10000020,387113⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨10,651,10000011,394827⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨14,1023,9999825,405748⟩,
    ⟨1,74,9999990,406942⟩,
    ⟨5,372,10000104,407452⟩,
    ⟨7,527,9999825,408571⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨10,837,9999639,418588⟩,
    ⟨1,85,9999995,420045⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨14,1209,20000487,421543⟩,
    ⟨1,87,10000041,422244⟩,
    ⟨1,91,9999990,426494⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨5,496,9999856,434652⟩,
    ⟨7,713,9999825,437151⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨1,106,10000040,440920⟩,
    ⟨1,111,19999980,445278⟩,
    ⟨14,1581,9999825,446907⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨10,1209,9999639,453356⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨1,122,19999948,454212⟩,
    ⟨1,124,9999980,455750⟩,
    ⟨14,1767,9999453,457423⟩,
    ⟨1,129,20000031,459487⟩,
    ⟨1,134,10000018,463083⟩,
    ⟨7,961,10000166,465373⟩,
    ⟨1,140,10000060,467224⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨1,143,19999980,469229⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨1,147,9999969,471837⟩,
    ⟨14,2139,9999825,475487⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨10,1581,9999825,478720⟩,
    ⟨1,159,9999987,479257⟩,
    ⟨5,806,10000042,480556⟩,
    ⟨7,1147,9999546,482102⟩,
    ⟨1,165,9999990,482759⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨1,169,10000068,485024⟩,
    ⟨5,868,10000228,487563⟩,
    ⟨1,175,10000025,488322⟩,
    ⟨10,1767,20000673,489236⟩,
    ⟨1,178,10000040,489929⟩,
    ⟨14,2511,9998802,490647⟩,
    ⟨7,1271,10000228,491807⟩,
    ⟨1,183,20000070,492548⟩,
    ⟨1,184,10000032,493064⟩,
    ⟨1,187,20000024,494593⟩,
    ⟨14,2635,9999825,495205⟩,
    ⟨1,192,9999936,497088⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨1,195,9999990,498553⟩,
    ⟨7,1395,9999360,500609⟩,
    ⟨2,403,20000084,501654⟩,
    ⟨1,202,20000020,501888⟩,
    ⟨14,2883,10001127,503709⟩,
    ⟨1,206,10000064,503742⟩,
    ⟨1,209,10000023,505109⟩,
    ⟨1,210,9999990,505560⟩,
    ⟨1,213,20000061,506901⟩,
    ⟨1,216,9999936,508224⟩,
    ⟨1,219,19999956,509528⟩,
    ⟨1,237,9999978,516996⟩,
    ⟨1,247,20000084,520904⟩,
    ⟨1,254,6384036,523546⟩,
    ⟨1,264,5739360,527197⟩,
    ⟨1,272,19999888,530019⟩,
    ⟨1,275,10000100,531057⟩,
    ⟨1,295,9999910,537694⟩,
    ⟨1,299,10000055,538968⟩,
    ⟨1,303,9999909,540224⟩,
    ⟨1,320,20000000,545385⟩,
    ⟨1,324,19999872,546560⟩,
    ⟨1,338,10000068,550560⟩,
    ⟨1,342,20000160,551672⟩,
    ⟨1,382,20600114,562130⟩,
    ⟨1,392,19999840,564573⟩,
    ⟨1,397,20000066,565771⟩,
    ⟨1,414,10000170,569736⟩,
    ⟨1,449,32723569,577409⟩,
    ⟨1,455,23620870,578664⟩,
    ⟨1,468,19999980,581328⟩,
    ⟨1,481,9999990,583918⟩,
    ⟨1,487,40000232,585090⟩,
    ⟨1,501,6384243,587770⟩,
    ⟨1,514,9999870,590192⟩,
    ⟨1,528,14260752,592733⟩,
    ⟨1,543,19999776,595382⟩,
    ⟨1,558,29999754,597958⟩,
    ⟨1,581,10000172,601777⟩,
    ⟨1,622,21679810,608224⟩,
    ⟨1,630,1941030,609432⟩,
    ⟨1,666,14699286,614686⟩,
    ⟨1,675,15300900,615956⟩,
    ⟨1,693,9999990,618444⟩,
    ⟨1,703,20000350,619798⟩,
    ⟨1,722,20000122,622320⟩,
    ⟨1,732,30000288,623620⟩,
    ⟨1,762,43015662,627418⟩,
    ⟨1,783,15265368,629988⟩,
    ⟨1,805,20000225,632608⟩,
    ⟨1,838,19999708,636407⟩,
    ⟨1,861,6177675,638967⟩,
    ⟨1,873,16576524,640276⟩,
    ⟨1,909,26379180,644096⟩,
    ⟨1,922,36609854,645439⟩,
    ⟨1,947,5738820,647968⟩,
    ⟨1,987,27965658,651880⟩,
    ⟨1,1042,20000148,657007⟩,
    ⟨1,1085,10000445,660830⟩,
    ⟨1,1115,10000435,663409⟩,
    ⟨1,1130,2762850,664673⟩,
    ⟨1,1161,14146785,667231⟩,
    ⟨1,1193,9999726,669802⟩,
    ⟨1,1209,60000252,671062⟩,
    ⟨1,1260,43797600,674968⟩,
    ⟨1,1277,17236946,676236⟩,
    ⟨1,1294,33995968,677486⟩,
    ⟨1,1330,5301380,680080⟩,
    ⟨1,1385,32349445,683912⟩,
    ⟨1,1404,19999980,685200⟩,
    ⟨1,1482,52910364,690312⟩,
    ⟨1,1523,10000018,692892⟩,
    ⟨1,1544,4261440,694187⟩,
    ⟨1,1630,8932400,699312⟩,
    ⟨1,1652,33383616,700579⟩,
    ⟨1,1698,34754664,703176⟩,
    ⟨1,1768,823888,706995⟩,
    ⟨1,1792,20000512,708270⟩,
    ⟨1,1842,4260546,710872⟩,
    ⟨1,1892,2319592,713404⟩,
    ⟨1,1945,28951325,716017⟩,
    ⟨1,2168,1430880,726279⟩,
    ⟨1,2227,12370985,728818⟩,
    ⟨1,2351,33337180,733941⟩,
    ⟨1,2384,11757888,735259⟩,
    ⟨1,2416,29528352,736520⟩,
    ⟨1,2551,11772865,741660⟩,
    ⟨1,2586,36842742,742949⟩,
    ⟨1,2730,69055350,748072⟩]

private def tail : List Tail := ⟨7440,2517348154⟩ :: [
    ⟨2,149⟩,
    ⟨8,284⟩,
    ⟨20,871⟩,
    ⟨58,1565⟩,
    ⟨485,3832⟩,
    ⟨1782,13613402⟩,
    ⟨1837,18641480⟩,
    ⟨2102,39998733⟩,
    ⟨3140,9798180⟩,
    ⟨5850,1516579⟩]

private def early : List Tail := [
    ⟨2,149⟩,
    ⟨8,284⟩,
    ⟨20,871⟩,
    ⟨58,1565⟩,
    ⟨485,3832⟩,
    ⟨1782,13613402⟩,
    ⟨1837,18641480⟩,
    ⟨2102,39998733⟩,
    ⟨3140,9798180⟩,
    ⟨5850,1516579⟩]
private def late : List Tail := [
    ⟨7443,40956270⟩,
    ⟨7539,88098223⟩,
    ⟨8655,24997435⟩,
    ⟨10707,4562495⟩,
    ⟨11604,24290558⟩,
    ⟨12867,92177725⟩,
    ⟨17778,22532229⟩,
    ⟨32124,31058390⟩,
    ⟨59551,256275912⟩,
    ⟨67177,33663181⟩,
    ⟨81251,113131177⟩,
    ⟨206429,59111952⟩,
    ⟨238080,1642917532⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨31,14⟩,
    ⟨31,10⟩]

private theorem posPiece0 : Sharp.ratedOK 124 40322 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 124 40322 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 124 40322 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 124 40322 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 124 40322 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 124 40322 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 124 10000000 353058 40322 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 28 40 56 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 25652505 2557074259 2883 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 56 10000000 37 1 1 0 7441 2557074259 25 2883 = true := by
  decide +kernel

private theorem win31_14_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 56 10000000 44 31 14 0 3361 2557074259 28 2883 = true := by
  decide +kernel

private theorem win31_10_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 56 10000000 43 31 10 0 2401 2557074259 27 2883 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 28 40 56 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win31_14_0)
      (Packed.cons (Fast6.window_sound rates win31_10_0)
      Packed.nil)))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) 21136371 2540891428 2883 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 37 3 2480 4960 21136371 2540891428 24 2883 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7440 14880 :=
  (Bands.prune (j:=2) (k:=1) (s:=2480) (t:=4960) (u:=3)
      (by decide) (l:=7440) (h:=14880) rfl rfl posRate2 negRate1
      (Fast6.endpoints rates0 band0_0))

private theorem negRate3 :
    Bands.exactRates ((raw neg).take 3) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) 17319141 2537074198 2883 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 38 6 2480 4960 17319141 2537074198 24 2883 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 14880 29760 :=
  (Bands.prune (j:=2) (k:=3) (s:=2480) (t:=4960) (u:=6)
      (by decide) (l:=14880) (h:=29760) rfl rfl posRate2 negRate3
      (Fast6.endpoints rates1 band1_0))

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) 17319141 2537074198 2883 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 40 6 4960 9920 17319141 2537074198 25 2883 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 29760 59520 :=
  (Bands.prune (j:=2) (k:=3) (s:=4960) (t:=9920) (u:=6)
      (by decide) (l:=29760) (h:=59520) rfl rfl posRate2 negRate3
      (Fast6.endpoints rates2 band2_0))

private theorem posRate11 :
    Bands.exactRates ((raw pos).take 11) = true := by
  decide +kernel

private theorem negRate10 :
    Bands.exactRates ((raw neg).take 10) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 11 10)
      (Bands.reduced (raw neg) (raw pos) 10 11) 11201648 2447532982 2883 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 11 10)
      (Bands.reduced (raw neg) (raw pos) 10 11) (early ++ late)
      (((raw neg).take 10).map Term.w).sum 40 31 1920 3840 11201648 2447532982 24 2883 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 59520 119040 :=
  (Bands.prune (j:=11) (k:=10) (s:=1920) (t:=3840) (u:=31)
      (by decide) (l:=59520) (h:=119040) rfl rfl posRate11 negRate10
      (Fast6.endpoints rates3 band3_0))

private theorem rates4 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 11 10)
      (Bands.reduced (raw neg) (raw pos) 10 11) 11201648 2447532982 2883 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 11 10)
      (Bands.reduced (raw neg) (raw pos) 10 11) (early ++ late)
      (((raw neg).take 10).map Term.w).sum 42 31 3840 7680 11201648 2447532982 25 2883 = true := by
  decide +kernel

private theorem segment4 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 119040 238080 :=
  (Bands.prune (j:=11) (k:=10) (s:=3840) (t:=7680) (u:=31)
      (by decide) (l:=119040) (h:=238080) rfl rfl posRate11 negRate10
      (Fast6.endpoints rates4 band4_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7440 238080 :=
  (Bands.join
      (Bands.join
      segment0
      segment1)
      (Bands.join
      segment2
      (Bands.join
      segment3
      segment4)))

theorem f7_10_14 {k s : ℕ} (hk : 40322 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (28*k) (40*k+s) (56*k) (353058^k) A B D := by
  refine Sharp.common_of_sweep (x:=28) (y:=40) (z:=56) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_14_10 {k s : ℕ} (hk : 40322 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (28*k) (56*k+s) (40*k) (353058^k) A B D := by
  refine Sharp.common_of_sweep (x:=28) (y:=56) (z:=40) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (28*k) (56*k) (40*k) q = doubleCarry (28*k) (40*k) (56*k) q := by
    unfold doubleCarry
    rw [show 28*k + 56*k + 40*k = 28*k + 40*k + 56*k by ac_rfl,
      show 28*k/q + 56*k/q + 40*k/q = 28*k/q + 40*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f10_7_14 {k s : ℕ} (hk : 40322 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (40*k) (28*k+s) (56*k) (353058^k) A B D := by
  refine Sharp.common_of_sweep (x:=40) (y:=28) (z:=56) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (40*k) (28*k) (56*k) q = doubleCarry (28*k) (40*k) (56*k) q := by
    unfold doubleCarry
    rw [show 40*k + 28*k + 56*k = 28*k + 40*k + 56*k by ac_rfl,
      show 40*k/q + 28*k/q + 56*k/q = 28*k/q + 40*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f10_14_7 {k s : ℕ} (hk : 40322 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (40*k) (56*k+s) (28*k) (353058^k) A B D := by
  refine Sharp.common_of_sweep (x:=40) (y:=56) (z:=28) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (40*k) (56*k) (28*k) q = doubleCarry (28*k) (40*k) (56*k) q := by
    unfold doubleCarry
    rw [show 40*k + 56*k + 28*k = 28*k + 40*k + 56*k by ac_rfl,
      show 40*k/q + 56*k/q + 28*k/q = 28*k/q + 40*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f14_7_10 {k s : ℕ} (hk : 40322 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (56*k) (28*k+s) (40*k) (353058^k) A B D := by
  refine Sharp.common_of_sweep (x:=56) (y:=28) (z:=40) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (56*k) (28*k) (40*k) q = doubleCarry (28*k) (40*k) (56*k) q := by
    unfold doubleCarry
    rw [show 56*k + 28*k + 40*k = 28*k + 40*k + 56*k by ac_rfl,
      show 56*k/q + 28*k/q + 40*k/q = 28*k/q + 40*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f14_10_7 {k s : ℕ} (hk : 40322 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (56*k) (40*k+s) (28*k) (353058^k) A B D := by
  refine Sharp.common_of_sweep (x:=56) (y:=40) (z:=28) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (56*k) (40*k) (28*k) q = doubleCarry (28*k) (40*k) (56*k) q := by
    unfold doubleCarry
    rw [show 56*k + 40*k + 28*k = 28*k + 40*k + 56*k by ac_rfl,
      show 56*k/q + 40*k/q + 28*k/q = 28*k/q + 40*k/q + 56*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
