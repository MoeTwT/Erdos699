module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (4, 13, 16)

The floor estimates use 349 rational frequencies and end at
190080. The coefficient bound applies at every index from 37878.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,9999950,65536⟩,
    ⟨1,5,10000000,152169⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨16,165,9999990,220615⟩,
    ⟨13,198,9999990,257485⟩,
    ⟨16,297,9999990,276189⟩,
    ⟨13,297,9999990,295821⟩,
    ⟨13,330,9999990,305783⟩,
    ⟨16,429,9999990,310957⟩,
    ⟨8,231,9999990,317964⟩,
    ⟨13,462,9999990,337596⟩,
    ⟨1,37,9999990,341406⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨1,43,9999994,355615⟩,
    ⟨16,693,9999990,356300⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨1,53,9999987,375384⟩,
    ⟨13,726,9999924,380330⟩,
    ⟨1,57,10000023,382264⟩,
    ⟨16,957,9999693,386818⟩,
    ⟨13,792,9999792,388557⟩,
    ⟨1,63,9999990,391727⟩,
    ⟨16,1023,9999825,393123⟩,
    ⟨1,68,10000012,398947⟩,
    ⟨1,70,9999990,401688⟩,
    ⟨1,71,9999995,403029⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨1,73,9999978,405656⟩,
    ⟨16,1221,9999990,409852⟩,
    ⟨1,81,10000017,415488⟩,
    ⟨13,1089,10000287,418666⟩,
    ⟨1,84,10000032,418926⟩,
    ⟨16,1353,10000023,419557⟩,
    ⟨13,1122,10000386,421489⟩,
    ⟨1,88,9999968,423325⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨8,759,9999825,430437⟩,
    ⟨13,1254,9999396,432005⟩,
    ⟨16,1551,9999297,432470⟩,
    ⟨1,99,9999990,434461⟩,
    ⟨1,101,10000010,436352⟩,
    ⟨1,103,9999961,438206⟩,
    ⟨1,104,10000016,439120⟩,
    ⟨1,105,9999990,440024⟩,
    ⟨1,107,10000006,441808⟩,
    ⟨1,109,9999987,443559⟩,
    ⟨16,1749,10000782,443830⟩,
    ⟨8,891,9999693,445597⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨13,1518,10000584,450069⟩,
    ⟨16,1881,9999396,450709⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨16,2013,10000584,457122⟩,
    ⟨13,1650,10000650,457953⟩,
    ⟨13,1683,10000386,459825⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,132,10000056,461661⟩,
    ⟨1,137,10000041,465176⟩,
    ⟨1,138,10000032,465864⟩,
    ⟨1,139,9999938,466546⟩,
    ⟨1,140,10000060,467224⟩,
    ⟨16,2277,10000584,468773⟩,
    ⟨13,1881,20000673,470341⟩,
    ⟨1,147,9999969,471837⟩,
    ⟨13,1914,10000650,471986⟩,
    ⟨16,2409,9999759,474101⟩,
    ⟨1,154,9999990,476236⟩,
    ⟨13,2046,10000848,478291⟩,
    ⟨16,2541,9998835,479145⟩,
    ⟨8,1287,9999990,480365⟩,
    ⟨16,2607,10000452,481569⟩,
    ⟨1,167,9999960,483898⟩,
    ⟨1,169,10000068,485024⟩,
    ⟨1,170,19999990,485581⟩,
    ⟨1,173,9999919,487235⟩,
    ⟨1,175,10000025,488322⟩,
    ⟨1,177,9999969,489396⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,180,10000080,490986⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨16,2937,10000485,492839⟩,
    ⟨8,1485,9999990,493895⟩,
    ⟨1,187,10000012,494593⟩,
    ⟨13,2442,9999990,495020⟩,
    ⟨13,2475,20000475,496289⟩,
    ⟨13,2508,9999396,497541⟩,
    ⟨1,197,9999917,499518⟩,
    ⟨1,200,10000000,500947⟩,
    ⟨4,825,9999825,503857⟩,
    ⟨13,2706,9998670,504725⟩,
    ⟨16,3333,9999000,504797⟩,
    ⟨1,222,25528446,510814⟩,
    ⟨1,225,4471650,512083⟩,
    ⟨1,228,10000080,513336⟩,
    ⟨1,231,19999980,514572⟩,
    ⟨1,237,9999978,516996⟩,
    ⟨1,241,10000054,518579⟩,
    ⟨1,247,10000042,520904⟩,
    ⟨1,268,20000036,528619⟩,
    ⟨1,272,10000080,530019⟩,
    ⟨1,283,10000088,533768⟩,
    ⟨1,291,7869513,536403⟩,
    ⟨1,307,9999911,541464⟩,
    ⟨1,311,39999887,542688⟩,
    ⟨1,320,10000000,545385⟩,
    ⟨1,324,9999936,546560⟩,
    ⟨1,342,20000160,551672⟩,
    ⟨1,357,19999854,555730⟩,
    ⟨1,371,10924466,559367⟩,
    ⟨1,403,30000126,567190⟩,
    ⟨1,408,10000080,568356⟩,
    ⟨1,431,10000062,573541⟩,
    ⟨1,437,9999871,574848⟩,
    ⟨1,449,5528537,577409⟩,
    ⟨1,468,16812900,581328⟩,
    ⟨1,521,10000074,591471⟩,
    ⟨1,528,29999904,592733⟩,
    ⟨1,573,19999992,600466⟩,
    ⟨1,589,7869629,603070⟩,
    ⟨1,597,9999750,604345⟩,
    ⟨1,605,10000045,605604⟩,
    ⟨1,614,19999822,607000⟩,
    ⟨1,639,29999772,610774⟩,
    ⟨1,648,21097584,612096⟩,
    ⟨1,675,27537300,615956⟩,
    ⟨1,703,13186874,619798⟩,
    ⟨1,752,8583328,626169⟩,
    ⟨1,773,14472106,628773⟩,
    ⟨1,783,20000169,629988⟩,
    ⟨1,827,33408319,635158⟩,
    ⟨1,850,19999650,637751⟩,
    ⟨1,861,40210422,638967⟩,
    ⟨1,922,10000012,645439⟩,
    ⟨1,960,16812480,649257⟩,
    ⟨1,987,29999865,651880⟩,
    ⟨1,1014,40000272,654432⟩,
    ⟨1,1028,10000384,655728⟩,
    ⟨1,1100,26506700,662129⟩,
    ⟨1,1115,8007930,663409⟩,
    ⟨1,1161,30000240,667231⟩,
    ⟨1,1193,9999726,669802⟩,
    ⟨1,1226,25527772,672382⟩,
    ⟨1,1243,9999935,673684⟩,
    ⟨1,1277,49999658,676236⟩,
    ⟨1,1312,8416480,678792⟩,
    ⟨1,1330,22369270,680080⟩,
    ⟨1,1366,56693098,682606⟩,
    ⟨1,1423,6813324,686471⟩,
    ⟨1,1443,5317455,687790⟩,
    ⟨1,1482,25528932,690312⟩,
    ⟨1,1503,12461373,691642⟩,
    ⟨1,1565,6602735,695464⟩,
    ⟨1,1586,12293086,696724⟩,
    ⟨1,1652,30682596,700579⟩,
    ⟨1,1698,19999044,703176⟩,
    ⟨1,1744,47658288,705703⟩,
    ⟨1,1817,20066948,709580⟩,
    ⟨1,1892,123085952,713404⟩,
    ⟨1,1971,6265809,717272⟩,
    ⟨1,1998,16841142,718559⟩,
    ⟨1,2053,1164051,721126⟩,
    ⟨1,2081,36704678,722407⟩,
    ⟨1,2138,50845916,724962⟩,
    ⟨1,2288,61416784,731373⟩,
    ⟨1,2320,17657520,732686⟩,
    ⟨1,2416,44415744,736520⟩,
    ⟨1,2483,12119523,739106⟩,
    ⟨1,2517,3619446,740392⟩,
    ⟨1,2551,9788187,741660⟩,
    ⟨1,2657,45333734,745510⟩,
    ⟨1,2693,67505431,746782⟩]

private def neg : List Rated := [
    ⟨16,33,9999990,68445⟩,
    ⟨13,66,9999990,153613⟩,
    ⟨13,99,9999990,191949⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,18,10000008,273280⟩,
    ⟨1,21,9999990,287854⟩,
    ⟨1,25,10000000,304339⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨1,28,10000004,315054⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨8,297,9999990,341725⟩,
    ⟨4,165,9999990,351687⟩,
    ⟨13,561,9999825,355953⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨13,627,10000023,366469⟩,
    ⟨16,891,9999693,380061⟩,
    ⟨4,231,9999990,383500⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨1,60,10000020,387113⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨13,825,9999825,392417⟩,
    ⟨1,64,10000000,393215⟩,
    ⟨13,924,10000452,403132⟩,
    ⟨16,1155,9999990,404598⟩,
    ⟨13,957,9999693,406450⟩,
    ⟨1,74,9999990,406942⟩,
    ⟨13,990,9999990,409655⟩,
    ⟨1,77,9999990,410700⟩,
    ⟨16,1287,9999990,414829⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨1,85,9999995,420045⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨8,693,9999990,421836⟩,
    ⟨1,91,9999990,426494⟩,
    ⟨16,1485,9999990,428359⟩,
    ⟨1,94,20000004,429561⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨8,825,9999825,438321⟩,
    ⟨13,1353,10000023,439189⟩,
    ⟨1,106,10000040,440920⟩,
    ⟨13,1386,9999990,441468⟩,
    ⟨4,429,9999990,442029⟩,
    ⟨13,1419,9999693,443693⟩,
    ⟨1,110,9999990,444423⟩,
    ⟨16,1815,10000650,447332⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨13,1485,9999990,447991⟩,
    ⟨1,117,9999990,450256⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨13,1551,9999297,452102⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨16,2079,9999990,460172⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨16,2145,19999980,463127⟩,
    ⟨1,135,9999990,463786⟩,
    ⟨13,1782,10000584,465229⟩,
    ⟨13,1815,10000650,466964⟩,
    ⟨1,141,10000002,467897⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨8,1155,9999990,470134⟩,
    ⟨1,145,10000070,470542⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨16,2475,9999000,476657⟩,
    ⟨1,155,9999980,476848⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,159,9999987,479257⟩,
    ⟨1,160,10000000,479849⟩,
    ⟨1,161,10000032,480438⟩,
    ⟨1,165,9999990,482759⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨13,2178,9999198,484202⟩,
    ⟨8,1353,10000023,485093⟩,
    ⟨13,2211,10000353,485624⟩,
    ⟨1,176,9999968,488861⟩,
    ⟨13,2310,9999990,489766⟩,
    ⟨1,178,10000040,489929⟩,
    ⟨16,2871,9999693,490690⟩,
    ⟨13,2343,9999924,491107⟩,
    ⟨13,2376,10000584,492429⟩,
    ⟨1,185,9999990,493576⟩,
    ⟨13,2409,9999759,493733⟩,
    ⟨16,3003,9999990,494940⟩,
    ⟨4,759,9999825,495973⟩,
    ⟨1,194,9999924,498067⟩,
    ⟨1,195,9999990,498553⟩,
    ⟨13,2541,9998835,498777⟩,
    ⟨1,202,10000010,501888⟩,
    ⟨8,1617,9999528,501947⟩,
    ⟨13,2640,10000320,502391⟩,
    ⟨16,3267,10000287,502906⟩,
    ⟨1,205,9999900,503282⟩,
    ⟨13,2673,9999693,503565⟩,
    ⟨1,206,10000064,503742⟩,
    ⟨1,213,20000061,506901⟩,
    ⟨1,216,20000088,508224⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,251,7658763,522423⟩,
    ⟨1,254,17869408,523546⟩,
    ⟨1,257,14471670,524656⟩,
    ⟨1,264,20000112,527197⟩,
    ⟨1,287,9999941,535095⟩,
    ⟨1,295,17869625,537694⟩,
    ⟨1,299,10000055,538968⟩,
    ⟨1,303,30000030,540224⟩,
    ⟨1,316,10000136,544196⟩,
    ⟨1,329,9999955,548008⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,347,9999846,553044⟩,
    ⟨1,352,29999904,554397⟩,
    ⟨1,376,924584,560633⟩,
    ⟨1,387,10000080,563359⟩,
    ⟨1,392,9999920,564573⟩,
    ⟨1,420,10000200,571096⟩,
    ⟨1,425,9999825,572215⟩,
    ⟨1,443,15528479,576137⟩,
    ⟨1,455,9999990,578664⟩,
    ⟨1,474,6812802,582532⟩,
    ⟨1,481,9999990,583918⟩,
    ⟨1,501,22341093,587770⟩,
    ⟨1,507,2130414,588896⟩,
    ⟨1,514,5528584,590192⟩,
    ⟨1,536,10000152,594155⟩,
    ⟨1,566,20000176,599304⟩,
    ⟨1,581,7869645,601777⟩,
    ⟨1,622,40000198,608224⟩,
    ⟨1,630,19999980,609432⟩,
    ⟨1,657,6265809,613400⟩,
    ⟨1,666,2368962,614686⟩,
    ⟨1,684,36692496,617208⟩,
    ⟨1,693,23306976,618444⟩,
    ⟨1,712,3186912,621001⟩,
    ⟨1,722,9999700,622320⟩,
    ⟨1,732,9999852,623620⟩,
    ⟨1,742,924532,624903⟩,
    ⟨1,762,22130766,627418⟩,
    ⟨1,794,9999636,631307⟩,
    ⟨1,838,43618738,636407⟩,
    ⟨1,873,17869437,640276⟩,
    ⟨1,885,12130695,641566⟩,
    ⟨1,897,20000409,642840⟩,
    ⟨1,934,26812338,646661⟩,
    ⟨1,973,20000015,650529⟩,
    ⟨1,1000,10000000,653117⟩,
    ⟨1,1070,14682540,659514⟩,
    ⟨1,1085,26285210,660830⟩,
    ⟨1,1130,23546940,664673⟩,
    ⟨1,1145,30000145,665919⟩,
    ⟨1,1177,30000553,668526⟩,
    ⟨1,1209,20000487,671062⟩,
    ⟨1,1260,19999980,674968⟩,
    ⟨1,1294,45480218,677486⟩,
    ⟨1,1348,80834168,681351⟩,
    ⟨1,1385,6692320,683912⟩,
    ⟨1,1544,14471912,694187⟩,
    ⟨1,1608,34284168,698027⟩,
    ⟨1,1630,28733640,699312⟩,
    ⟨1,1675,6380075,701886⟩,
    ⟨1,1721,40211165,704448⟩,
    ⟨1,1792,3308032,708270⟩,
    ⟨1,1842,24288612,710872⟩,
    ⟨1,1867,76403241,712147⟩,
    ⟨1,1918,29999438,714695⟩,
    ⟨1,1945,10339620,716017⟩,
    ⟨1,2025,49877775,719828⟩,
    ⟨1,2109,33187224,723671⟩,
    ⟨1,2197,13197379,727536⟩,
    ⟨1,2227,33536393,728818⟩,
    ⟨1,2351,1403547,733941⟩,
    ⟨1,2384,36537184,735259⟩,
    ⟨1,2449,47532641,737802⟩,
    ⟨1,2586,46542828,742949⟩,
    ⟨1,2621,50768770,744220⟩,
    ⟨1,2730,17529330,748072⟩]

private def tail : List Tail := ⟨5940,2610365550⟩ :: [
    ⟨157,3919⟩,
    ⟨1656,15617027⟩,
    ⟨1970,7817881⟩,
    ⟨3147,36768195⟩,
    ⟨4223,774016⟩,
    ⟨5328,6931782⟩]

private def early : List Tail := [
    ⟨157,3919⟩,
    ⟨1656,15617027⟩,
    ⟨1970,7817881⟩,
    ⟨3147,36768195⟩,
    ⟨4223,774016⟩,
    ⟨5328,6931782⟩]
private def late : List Tail := [
    ⟨6005,74370092⟩,
    ⟨6219,16513256⟩,
    ⟨6929,42505862⟩,
    ⟨10889,26710801⟩,
    ⟨11615,24441044⟩,
    ⟨12849,22458913⟩,
    ⟨17553,21483330⟩,
    ⟨25656,58426445⟩,
    ⟨27714,25047485⟩,
    ⟨30882,25893843⟩,
    ⟨32334,34532769⟩,
    ⟨62826,22375472⟩,
    ⟨97008,105256321⟩,
    ⟨185808,73219296⟩,
    ⟨190080,1969217801⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨33,16⟩,
    ⟨33,13⟩]

private theorem posPiece0 : Sharp.ratedOK 132 37878 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 132 37878 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 132 37878 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 132 37878 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 132 37878 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 132 37878 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 132 10000000 518 37878 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 16 52 64 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 23142916 2676022105 3333 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 16 52 64 10000000 37 1 1 0 5941 2676022105 25 3333 = true := by
  decide +kernel

private theorem win33_16_0 :
    Fast6.window (raw pos) (raw neg) tail 16 52 64 10000000 44 33 16 0 2881 2676022105 28 3333 = true := by
  decide +kernel

private theorem win33_13_0 :
    Fast6.window (raw pos) (raw neg) tail 16 52 64 10000000 43 33 13 0 2341 2676022105 27 3333 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 16 52 64 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win33_16_0)
      (Packed.cons (Fast6.window_sound rates win33_13_0)
      Packed.nil)))

private theorem posRate0 :
    Bands.exactRates ((raw pos).take 0) = true := by
  decide +kernel

private theorem negRate0 :
    Bands.exactRates ((raw neg).take 0) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 0 0)
      (Bands.reduced (raw neg) (raw pos) 0 0) 23142916 2676022105 3333 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 0 0)
      (Bands.reduced (raw neg) (raw pos) 0 0) (early ++ late)
      (((raw neg).take 0).map Term.w).sum 39 1 5940 11880 23142916 2676022105 26 3333 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 5940 11880 :=
  (Bands.prune (j:=0) (k:=0) (s:=5940) (t:=11880) (u:=1)
      (by decide) (l:=5940) (h:=11880) rfl rfl posRate0 negRate0
      (Fast6.endpoints rates0 band0_0))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 18294436 2666173650 3333 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 39 3 3960 7920 18294436 2666173650 25 3333 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 11880 23760 :=
  (Bands.prune (j:=1) (k:=1) (s:=3960) (t:=7920) (u:=3)
      (by decide) (l:=11880) (h:=23760) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate2 :
    Bands.exactRates ((raw neg).take 2) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) 16324741 2656203955 3333 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) (early ++ late)
      (((raw neg).take 2).map Term.w).sum 40 6 3960 7920 16324741 2656203955 25 3333 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 23760 47520 :=
  (Bands.prune (j:=2) (k:=2) (s:=3960) (t:=7920) (u:=6)
      (by decide) (l:=23760) (h:=47520) rfl rfl posRate2 negRate2
      (Fast6.endpoints rates2 band2_0))

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) 16324741 2656203955 3333 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 2)
      (Bands.reduced (raw neg) (raw pos) 2 2) (early ++ late)
      (((raw neg).take 2).map Term.w).sum 42 6 7920 15840 16324741 2656203955 26 3333 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 47520 95040 :=
  (Bands.prune (j:=2) (k:=2) (s:=7920) (t:=15840) (u:=6)
      (by decide) (l:=47520) (h:=95040) rfl rfl posRate2 negRate2
      (Fast6.endpoints rates3 band3_0))

private theorem posRate4 :
    Bands.exactRates ((raw pos).take 4) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates4 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 4 4)
      (Bands.reduced (raw neg) (raw pos) 4 4) 14011611 2636289105 3333 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 4 4)
      (Bands.reduced (raw neg) (raw pos) 4 4) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 43 12 7920 15840 14011611 2636289105 26 3333 = true := by
  decide +kernel

private theorem segment4 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 95040 190080 :=
  (Bands.prune (j:=4) (k:=4) (s:=7920) (t:=15840) (u:=12)
      (by decide) (l:=95040) (h:=190080) rfl rfl posRate4 negRate4
      (Fast6.endpoints rates4 band4_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 5940 190080 :=
  (Bands.join
      (Bands.join
      segment0
      segment1)
      (Bands.join
      segment2
      (Bands.join
      segment3
      segment4)))

theorem f4_13_16 {k s : ℕ} (hk : 37878 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (16*k) (52*k+s) (64*k) (518^k) A B D := by
  refine Sharp.common_of_sweep (x:=16) (y:=52) (z:=64) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f4_16_13 {k s : ℕ} (hk : 37878 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (16*k) (64*k+s) (52*k) (518^k) A B D := by
  refine Sharp.common_of_sweep (x:=16) (y:=64) (z:=52) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (16*k) (64*k) (52*k) q = doubleCarry (16*k) (52*k) (64*k) q := by
    unfold doubleCarry
    rw [show 16*k + 64*k + 52*k = 16*k + 52*k + 64*k by ac_rfl,
      show 16*k/q + 64*k/q + 52*k/q = 16*k/q + 52*k/q + 64*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f13_4_16 {k s : ℕ} (hk : 37878 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (52*k) (16*k+s) (64*k) (518^k) A B D := by
  refine Sharp.common_of_sweep (x:=52) (y:=16) (z:=64) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (52*k) (16*k) (64*k) q = doubleCarry (16*k) (52*k) (64*k) q := by
    unfold doubleCarry
    rw [show 52*k + 16*k + 64*k = 16*k + 52*k + 64*k by ac_rfl,
      show 52*k/q + 16*k/q + 64*k/q = 16*k/q + 52*k/q + 64*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f13_16_4 {k s : ℕ} (hk : 37878 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (52*k) (64*k+s) (16*k) (518^k) A B D := by
  refine Sharp.common_of_sweep (x:=52) (y:=64) (z:=16) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (52*k) (64*k) (16*k) q = doubleCarry (16*k) (52*k) (64*k) q := by
    unfold doubleCarry
    rw [show 52*k + 64*k + 16*k = 16*k + 52*k + 64*k by ac_rfl,
      show 52*k/q + 64*k/q + 16*k/q = 16*k/q + 52*k/q + 64*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f16_4_13 {k s : ℕ} (hk : 37878 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (64*k) (16*k+s) (52*k) (518^k) A B D := by
  refine Sharp.common_of_sweep (x:=64) (y:=16) (z:=52) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (64*k) (16*k) (52*k) q = doubleCarry (16*k) (52*k) (64*k) q := by
    unfold doubleCarry
    rw [show 64*k + 16*k + 52*k = 16*k + 52*k + 64*k by ac_rfl,
      show 64*k/q + 16*k/q + 52*k/q = 16*k/q + 52*k/q + 64*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f16_13_4 {k s : ℕ} (hk : 37878 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (64*k) (52*k+s) (16*k) (518^k) A B D := by
  refine Sharp.common_of_sweep (x:=64) (y:=52) (z:=16) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (64*k) (52*k) (16*k) q = doubleCarry (16*k) (52*k) (64*k) q := by
    unfold doubleCarry
    rw [show 64*k + 52*k + 16*k = 16*k + 52*k + 64*k by ac_rfl,
      show 64*k/q + 52*k/q + 16*k/q = 16*k/q + 52*k/q + 64*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
