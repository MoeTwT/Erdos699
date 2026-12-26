module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (7, 10, 15)

The floor estimates use 356 rational frequencies and end at
491520. The coefficient bound applies at every index from 39062.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen.Factors
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

private def pos : List Rated := [
    ⟨1,2,10000036,65536⟩,
    ⟨1,3,9999999,103872⟩,
    ⟨5,32,10000000,175510⟩,
    ⟨5,48,9999984,213846⟩,
    ⟨3,32,10000000,223807⟩,
    ⟨15,224,10000032,255620⟩,
    ⟨1,17,9999995,267875⟩,
    ⟨1,19,10000004,278392⟩,
    ⟨15,352,9999968,298355⟩,
    ⟨1,25,10000000,304339⟩,
    ⟨15,416,9999808,314150⟩,
    ⟨1,30,9999990,321577⟩,
    ⟨1,31,10000011,324678⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨7,256,9999872,340305⟩,
    ⟨1,40,10000000,348777⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨5,208,10000016,352486⟩,
    ⟨3,128,10000000,354879⟩,
    ⟨7,320,10000000,361403⟩,
    ⟨1,49,10000018,367965⟩,
    ⟨1,53,9999987,375384⟩,
    ⟨7,384,10000128,378641⟩,
    ⟨1,59,10000028,385524⟩,
    ⟨5,304,10000080,388366⟩,
    ⟨15,928,10000128,390010⟩,
    ⟨1,64,20000000,393215⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨1,67,10000018,397547⟩,
    ⟨1,70,9999990,401688⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨1,73,9999978,405656⟩,
    ⟨5,368,10000032,406430⟩,
    ⟨1,78,9999990,411920⟩,
    ⟨15,1184,10000064,413044⟩,
    ⟨7,576,9999936,416977⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨15,1312,10000064,422750⟩,
    ⟨1,89,10000040,424393⟩,
    ⟨1,91,9999990,426494⟩,
    ⟨15,1376,9999392,427253⟩,
    ⟨5,464,10000128,428346⟩,
    ⟨1,96,10000032,431552⟩,
    ⟨1,99,9999990,434461⟩,
    ⟨7,704,19999936,435950⟩,
    ⟨1,102,9999978,437284⟩,
    ⟨1,104,10000016,439120⟩,
    ⟨3,320,20000000,441513⟩,
    ⟨1,112,10000032,446126⟩,
    ⟨1,113,10000048,446967⟩,
    ⟨1,114,9999966,447800⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨1,117,9999990,450256⟩,
    ⟨7,832,19999616,451745⟩,
    ⟨1,121,10000045,453434⟩,
    ⟨15,1888,10000736,457162⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨1,130,19999980,460217⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨5,672,10000032,463365⟩,
    ⟨1,137,10000041,465176⟩,
    ⟨5,688,10000080,465589⟩,
    ⟨1,138,10000032,465864⟩,
    ⟨15,2144,9999616,469185⟩,
    ⟨1,145,10000070,470542⟩,
    ⟨1,149,9999986,473115⟩,
    ⟨1,150,10000050,473747⟩,
    ⟨7,1056,10000320,474286⟩,
    ⟨15,2272,9999072,474667⟩,
    ⟨15,2336,10000416,477294⟩,
    ⟨5,784,9999920,477939⟩,
    ⟨1,160,10000000,479849⟩,
    ⟨1,163,10000050,481606⟩,
    ⟨1,165,9999990,482759⟩,
    ⟨1,168,20000064,484462⟩,
    ⟨1,169,10000068,485024⟩,
    ⟨5,848,9999616,485359⟩,
    ⟨3,512,9999872,485951⟩,
    ⟨5,864,9999936,487126⟩,
    ⟨7,1216,10000384,487625⟩,
    ⟨1,174,9999954,487780⟩,
    ⟨1,176,9999968,488861⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨1,185,9999990,493576⟩,
    ⟨1,186,20000022,494086⟩,
    ⟨5,944,9999792,495499⟩,
    ⟨15,2848,9999328,496031⟩,
    ⟨1,191,9999996,496594⟩,
    ⟨1,195,19999980,498553⟩,
    ⟨5,1008,10000368,501701⟩,
    ⟨7,1440,9999360,503611⟩,
    ⟨15,3104,10001088,504169⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,225,9999900,512083⟩,
    ⟨1,228,10000080,513336⟩,
    ⟨1,231,19999980,514572⟩,
    ⟨1,234,9999990,515792⟩,
    ⟨1,251,19999931,522423⟩,
    ⟨1,257,10000127,524656⟩,
    ⟨1,264,15390936,527197⟩,
    ⟨1,268,9359632,528619⟩,
    ⟨1,272,5249328,530019⟩,
    ⟨1,283,21258677,533768⟩,
    ⟨1,287,18741387,535095⟩,
    ⟨1,311,20000099,542688⟩,
    ⟨1,316,10000136,544196⟩,
    ⟨1,352,49999840,554397⟩,
    ⟨1,366,40000140,558084⟩,
    ⟨1,371,9999934,559367⟩,
    ⟨1,376,19999816,560633⟩,
    ⟨1,408,29999832,568356⟩,
    ⟨1,420,30000180,571096⟩,
    ⟨1,431,20000124,573541⟩,
    ⟨1,437,9999871,574848⟩,
    ⟨1,481,19999980,583918⟩,
    ⟨1,487,10000058,585090⟩,
    ⟨1,494,20000084,586440⟩,
    ⟨1,536,20640288,594155⟩,
    ⟨1,550,14750450,596593⟩,
    ⟨1,558,19999836,597958⟩,
    ⟨1,605,14242305,605604⟩,
    ⟨1,614,75757776,607000⟩,
    ⟨1,639,2393694,610774⟩,
    ⟨1,648,19999872,612096⟩,
    ⟨1,657,21658662,613400⟩,
    ⟨1,666,34505460,614686⟩,
    ⟨1,684,21396888,617208⟩,
    ⟨1,732,19999704,623620⟩,
    ⟨1,742,49999670,624903⟩,
    ⟨1,783,995193,629988⟩,
    ⟨1,794,639964,631307⟩,
    ⟨1,827,59999677,635158⟩,
    ⟨1,861,1258782,638967⟩,
    ⟨1,885,30744015,641566⟩,
    ⟨1,909,5500359,644096⟩,
    ⟨1,947,37877159,647968⟩,
    ⟨1,973,29999536,650529⟩,
    ⟨1,987,12592146,651880⟩,
    ⟨1,1000,30526000,653117⟩,
    ⟨1,1014,15769728,654432⟩,
    ⟨1,1028,5988100,655728⟩,
    ⟨1,1070,4768990,659514⟩,
    ⟨1,1085,4750130,660830⟩,
    ⟨1,1115,10000435,663409⟩,
    ⟨1,1161,30000240,667231⟩,
    ⟨1,1193,9999726,669802⟩,
    ⟨1,1260,12393360,674968⟩,
    ⟨1,1277,7605812,676236⟩,
    ⟨1,1312,3694592,678792⟩,
    ⟨1,1348,5153404,681351⟩,
    ⟨1,1385,45016655,683912⟩,
    ⟨1,1423,41296883,686471⟩,
    ⟨1,1443,29999970,687790⟩,
    ⟨1,1523,44229443,692892⟩,
    ⟨1,1544,24125000,694187⟩,
    ⟨1,1586,59005544,696724⟩,
    ⟨1,1608,4750032,698027⟩,
    ⟨1,1675,3371775,701886⟩,
    ⟨1,1698,10772112,703176⟩,
    ⟨1,1817,52603967,709580⟩,
    ⟨1,1867,23092923,712147⟩,
    ⟨1,1892,17279636,713404⟩,
    ⟨1,1945,9999245,716017⟩,
    ⟨1,2025,4293000,719828⟩,
    ⟨1,2081,29999696,722407⟩,
    ⟨1,2109,39644982,723671⟩,
    ⟨1,2138,5231686,724962⟩,
    ⟨1,2197,30000035,727536⟩,
    ⟨1,2288,5500352,731373⟩,
    ⟨1,2320,6386960,732686⟩,
    ⟨1,2351,71277618,733941⟩,
    ⟨1,2449,35498255,737802⟩,
    ⟨1,2483,41657291,739106⟩,
    ⟨1,2517,54472914,740392⟩,
    ⟨1,2621,59999932,744220⟩,
    ⟨1,2693,24845618,746782⟩]

private def neg : List Rated := [
    ⟨15,32,10000000,71638⟩,
    ⟨5,16,10000000,109974⟩,
    ⟨1,6,10000002,169408⟩,
    ⟨7,64,10000000,209233⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,15,10000005,256041⟩,
    ⟨5,96,10000032,279382⟩,
    ⟨3,64,10000000,289343⟩,
    ⟨1,24,10000008,300480⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨1,32,20000000,327680⟩,
    ⟨1,33,9999990,330589⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨7,288,9999936,351441⟩,
    ⟨5,224,10000032,359492⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨7,352,9999968,370414⟩,
    ⟨1,51,9999978,371748⟩,
    ⟨3,160,10000000,375977⟩,
    ⟨1,57,10000023,382264⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨7,416,9999808,386209⟩,
    ⟨1,62,20000022,390214⟩,
    ⟨5,336,10000032,397829⟩,
    ⟨1,69,10000032,400328⟩,
    ⟨5,352,9999968,402227⟩,
    ⟨7,512,9999872,405841⟩,
    ⟨1,74,9999990,406942⟩,
    ⟨3,224,10000032,407790⟩,
    ⟨1,75,9999975,408211⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨5,416,20000032,418022⟩,
    ⟨3,256,9999872,420415⟩,
    ⟨5,432,9999936,421590⟩,
    ⟨1,87,10000041,422244⟩,
    ⟨1,88,9999968,423325⟩,
    ⟨7,640,10000000,426939⟩,
    ⟨1,93,20000022,428550⟩,
    ⟨1,94,10000002,429561⟩,
    ⟨15,1568,10000704,439603⟩,
    ⟨7,736,10000032,440153⟩,
    ⟨1,106,19999974,440920⟩,
    ⟨7,768,10000128,444177⟩,
    ⟨1,111,9999990,445278⟩,
    ⟨7,800,10000000,448036⟩,
    ⟨3,352,19999936,450525⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨5,608,9999776,453902⟩,
    ⟨1,122,9999974,454212⟩,
    ⟨1,123,10000023,454984⟩,
    ⟨5,624,10000224,456358⟩,
    ⟨1,125,10000000,456509⟩,
    ⟨1,128,10000000,458752⟩,
    ⟨1,129,9999951,459487⟩,
    ⟨1,133,10000004,462374⟩,
    ⟨1,134,10000018,463083⟩,
    ⟨7,960,10000320,465275⟩,
    ⟨3,416,9999808,466319⟩,
    ⟨1,141,10000002,467897⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨1,144,9999936,469888⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨1,147,9999969,471837⟩,
    ⟨5,736,10000032,471966⟩,
    ⟨1,152,9999928,475000⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,159,9999987,479257⟩,
    ⟨5,816,10000080,481722⟩,
    ⟨15,2464,20000288,482338⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨7,1184,10000064,485103⟩,
    ⟨1,171,10000080,486136⟩,
    ⟨1,175,20000050,488322⟩,
    ⟨1,177,9999969,489396⟩,
    ⟨1,178,10000040,489929⟩,
    ⟨3,544,9999808,491683⟩,
    ⟨5,912,20000160,492238⟩,
    ⟨1,183,10000035,492548⟩,
    ⟨5,928,20000256,493882⟩,
    ⟨7,1312,10000064,494809⟩,
    ⟨1,189,9999990,495599⟩,
    ⟨15,2912,19999616,498132⟩,
    ⟨1,198,9999990,499997⟩,
    ⟨1,200,10000000,500947⟩,
    ⟨1,201,9999951,501419⟩,
    ⟨7,1408,9999616,501486⟩,
    ⟨1,202,10000010,501888⟩,
    ⟨1,205,9999900,503282⟩,
    ⟨1,206,10000064,503742⟩,
    ⟨1,208,10000016,504656⟩,
    ⟨1,216,9999936,508224⟩,
    ⟨1,219,19999956,509528⟩,
    ⟨1,244,19999948,519748⟩,
    ⟨1,254,9999980,523546⟩,
    ⟨1,261,9999954,526116⟩,
    ⟨1,275,30000025,531057⟩,
    ⟨1,279,9999918,532422⟩,
    ⟨1,295,9999910,537694⟩,
    ⟨1,299,10000055,538968⟩,
    ⟨1,303,30000030,540224⟩,
    ⟨1,307,9999911,541464⟩,
    ⟨1,320,10000000,545385⟩,
    ⟨1,324,9999936,546560⟩,
    ⟨1,333,19999980,549150⟩,
    ⟨1,338,10000068,550560⟩,
    ⟨1,357,9999927,555730⟩,
    ⟨1,361,20000122,556784⟩,
    ⟨1,382,19999992,562130⟩,
    ⟨1,387,20000160,563359⟩,
    ⟨1,392,30000152,564573⟩,
    ⟨1,397,10000033,565771⟩,
    ⟨1,443,744240,576137⟩,
    ⟨1,449,17342625,577409⟩,
    ⟨1,455,15500485,578664⟩,
    ⟨1,461,6412971,579903⟩,
    ⟨1,468,12123072,581328⟩,
    ⟨1,474,27876888,582532⟩,
    ⟨1,501,29999880,587770⟩,
    ⟨1,507,10000068,588896⟩,
    ⟨1,514,9999870,590192⟩,
    ⟨1,521,4646799,591471⟩,
    ⟨1,528,10744272,592733⟩,
    ⟨1,543,9999888,595382⟩,
    ⟨1,566,21258394,599304⟩,
    ⟨1,573,8741115,600466⟩,
    ⟨1,581,10000172,601777⟩,
    ⟨1,630,32393970,609432⟩,
    ⟨1,675,47559825,615956⟩,
    ⟨1,693,49999950,618444⟩,
    ⟨1,703,39999997,619798⟩,
    ⟨1,712,10000040,621001⟩,
    ⟨1,722,29999822,622320⟩,
    ⟨1,752,10000096,626169⟩,
    ⟨1,773,6385753,628773⟩,
    ⟨1,805,9999710,632608⟩,
    ⟨1,816,15249408,633892⟩,
    ⟨1,838,41258930,636407⟩,
    ⟨1,873,10000215,640276⟩,
    ⟨1,897,12657567,642840⟩,
    ⟨1,922,13587514,645439⟩,
    ⟨1,934,27877098,646661⟩,
    ⟨1,960,19999680,649257⟩,
    ⟨1,1042,15352828,657007⟩,
    ⟨1,1056,34292544,658269⟩,
    ⟨1,1100,14751000,662129⟩,
    ⟨1,1130,16413250,664673⟩,
    ⟨1,1145,13586570,665919⟩,
    ⟨1,1209,2983812,671062⟩,
    ⟨1,1226,47017100,672382⟩,
    ⟨1,1243,29999805,673684⟩,
    ⟨1,1330,33864460,680080⟩,
    ⟨1,1404,7876440,685200⟩,
    ⟨1,1462,13421160,689027⟩,
    ⟨1,1482,35960730,690312⟩,
    ⟨1,1503,36008874,691642⟩,
    ⟨1,1565,10000350,695464⟩,
    ⟨1,1630,32627710,699312⟩,
    ⟨1,1652,31658928,700579⟩,
    ⟨1,1721,19999741,704448⟩,
    ⟨1,1744,10000096,705703⟩,
    ⟨1,1792,11083520,708270⟩,
    ⟨1,1842,56910432,710872⟩,
    ⟨1,1918,9766456,714695⟩,
    ⟨1,1971,39313566,717272⟩,
    ⟨1,1998,3868128,718559⟩,
    ⟨1,2053,5988601,721126⟩,
    ⟨1,2227,49256786,728818⟩,
    ⟨1,2258,6243370,730125⟩,
    ⟨1,2384,94137008,735259⟩,
    ⟨1,2416,60868704,736520⟩,
    ⟨1,2551,64721421,741660⟩,
    ⟨1,2586,54916296,742949⟩,
    ⟨1,2657,640337,745510⟩,
    ⟨1,2730,9284730,748072⟩]

private def tail : List Tail := ⟨7680,2825175483⟩ :: [
    ⟨2,104⟩,
    ⟨8,276⟩,
    ⟨44,1318⟩,
    ⟨249,3816⟩,
    ⟨1855,19997359⟩,
    ⟨1858,25218088⟩,
    ⟨3021,34961541⟩]

private def early : List Tail := [
    ⟨2,104⟩,
    ⟨8,276⟩,
    ⟨44,1318⟩,
    ⟨249,3816⟩,
    ⟨1855,19997359⟩,
    ⟨1858,25218088⟩,
    ⟨3021,34961541⟩]
private def late : List Tail := [
    ⟨7870,3504916⟩,
    ⟨7978,56492114⟩,
    ⟨8188,65919320⟩,
    ⟨8318,25338159⟩,
    ⟨8446,22518025⟩,
    ⟨10942,10241400⟩,
    ⟨11134,22534168⟩,
    ⟨11758,60959236⟩,
    ⟨19029,16444080⟩,
    ⟨27453,174894421⟩,
    ⟨57144,6374192⟩,
    ⟨64048,33428558⟩,
    ⟨68624,77428287⟩,
    ⟨125976,35807606⟩,
    ⟨139176,61677718⟩,
    ⟨166512,37709675⟩,
    ⟨219288,22200206⟩,
    ⟨246912,164428621⟩,
    ⟨280560,76271019⟩,
    ⟨491520,1770821260⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨32,15⟩,
    ⟨16,5⟩,
    ⟨32,7⟩]

private theorem posPiece0 : Sharp.ratedOK 128 39062 (pos.take 128) := by
  decide +kernel

private def posRest0 : List Rated := pos.drop 128

private theorem posFinal : Sharp.ratedOK 128 39062 posRest0 := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 128 39062 pos :=
  (Sharp.ratedOK_split 128 pos posPiece0
    posFinal)

private theorem negPiece0 : Sharp.ratedOK 128 39062 (neg.take 128) := by
  decide +kernel

private def negRest0 : List Rated := neg.drop 128

private theorem negFinal : Sharp.ratedOK 128 39062 negRest0 := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 128 39062 neg :=
  (Sharp.ratedOK_split 128 neg negPiece0
    negFinal)

private theorem upper : Sharp.budget pos neg (early ++ late) 128 10000000 58065 39062 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 28 40 60 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 27272157 2879953161 3104 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 60 10000000 37 1 1 0 7681 2879953161 25 3104 = true := by
  decide +kernel

private theorem win32_15_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 60 10000000 44 32 15 0 3601 2879953161 28 3104 = true := by
  decide +kernel

private theorem win16_5_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 60 10000000 41 16 5 0 2401 2879953161 26 3104 = true := by
  decide +kernel

private theorem win32_7_0 :
    Fast6.window (raw pos) (raw neg) tail 28 40 60 10000000 41 32 7 0 1681 2879953161 26 3104 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 28 40 60 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win32_15_0)
      (Packed.cons (Fast6.window_sound rates win16_5_0)
      (Packed.cons (Fast6.window_sound rates win32_7_0)
      Packed.nil))))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate0 :
    Bands.exactRates ((raw neg).take 0) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) 27272157 2874953143 3104 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 0)
      (Bands.reduced (raw neg) (raw pos) 0 1) (early ++ late)
      (((raw neg).take 0).map Term.w).sum 38 2 3840 7680 27272157 2874953143 25 3104 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7680 15360 :=
  (Bands.prune (j:=1) (k:=0) (s:=3840) (t:=7680) (u:=2)
      (by decide) (l:=7680) (h:=15360) rfl rfl posRate1 negRate0
      (Fast6.endpoints rates0 band0_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) 22584657 2863598977 3104 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 1)
      (Bands.reduced (raw neg) (raw pos) 1 2) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 39 3 5120 10240 22584657 2863598977 25 3104 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 15360 30720 :=
  (Bands.prune (j:=2) (k:=1) (s:=5120) (t:=10240) (u:=3)
      (by decide) (l:=15360) (h:=30720) rfl rfl posRate2 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem posRate5 :
    Bands.exactRates ((raw pos).take 5) = true := by
  decide +kernel

private theorem negRate5 :
    Bands.exactRates ((raw neg).take 5) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 5 5)
      (Bands.reduced (raw neg) (raw pos) 5 5) 15699240 2830255241 3104 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 5 5)
      (Bands.reduced (raw neg) (raw pos) 5 5) (early ++ late)
      (((raw neg).take 5).map Term.w).sum 39 12 2560 5120 15699240 2830255241 24 3104 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 30720 61440 :=
  (Bands.prune (j:=5) (k:=5) (s:=2560) (t:=5120) (u:=12)
      (by decide) (l:=30720) (h:=61440) rfl rfl posRate5 negRate5
      (Fast6.endpoints rates2 band2_0))

private theorem posRate6 :
    Bands.exactRates ((raw pos).take 6) = true := by
  decide +kernel

private theorem negRate7 :
    Bands.exactRates ((raw neg).take 7) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 6 7)
      (Bands.reduced (raw neg) (raw pos) 7 6) 14727496 2819953110 3104 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 6 7)
      (Bands.reduced (raw neg) (raw pos) 7 6) (early ++ late)
      (((raw neg).take 7).map Term.w).sum 41 16 3840 7680 14727496 2819953110 25 3104 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 61440 122880 :=
  (Bands.prune (j:=6) (k:=7) (s:=3840) (t:=7680) (u:=16)
      (by decide) (l:=61440) (h:=122880) rfl rfl posRate6 negRate7
      (Fast6.endpoints rates3 band3_0))

private theorem posRate9 :
    Bands.exactRates ((raw pos).take 9) = true := by
  decide +kernel

private theorem negRate10 :
    Bands.exactRates ((raw neg).take 10) = true := by
  decide +kernel

private theorem rates4 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 9 10)
      (Bands.reduced (raw neg) (raw pos) 10 9) 13186810 2789953143 3104 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 9 10)
      (Bands.reduced (raw neg) (raw pos) 10 9) (early ++ late)
      (((raw neg).take 10).map Term.w).sum 42 24 5120 10240 13186810 2789953143 25 3104 = true := by
  decide +kernel

private theorem segment4 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 122880 245760 :=
  (Bands.prune (j:=9) (k:=10) (s:=5120) (t:=10240) (u:=24)
      (by decide) (l:=122880) (h:=245760) rfl rfl posRate9 negRate10
      (Fast6.endpoints rates4 band4_0))

private theorem posRate20 :
    Bands.exactRates ((raw pos).take 20) = true := by
  decide +kernel

private theorem negRate19 :
    Bands.exactRates ((raw neg).take 19) = true := by
  decide +kernel

private theorem rates5 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 20 19)
      (Bands.reduced (raw neg) (raw pos) 19 20) 10102044 2680031752 3104 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 20 19)
      (Bands.reduced (raw neg) (raw pos) 19 20) (early ++ late)
      (((raw neg).take 19).map Term.w).sum 43 48 5120 10240 10102044 2680031752 25 3104 = true := by
  decide +kernel

private theorem segment5 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 245760 491520 :=
  (Bands.prune (j:=20) (k:=19) (s:=5120) (t:=10240) (u:=48)
      (by decide) (l:=245760) (h:=491520) rfl rfl posRate20 negRate19
      (Fast6.endpoints rates5 band5_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7680 491520 :=
  (Bands.join
      (Bands.join
      segment0
      (Bands.join
      segment1
      segment2))
      (Bands.join
      segment3
      (Bands.join
      segment4
      segment5)))

theorem f7_10_15 {k s : ℕ} (hk : 39062 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (28*k) (40*k+s) (60*k) (58065^k) A B D := by
  refine Sharp.common_of_sweep (x:=28) (y:=40) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f7_15_10 {k s : ℕ} (hk : 39062 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (28*k) (60*k+s) (40*k) (58065^k) A B D := by
  refine Sharp.common_of_sweep (x:=28) (y:=60) (z:=40) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (28*k) (60*k) (40*k) q = doubleCarry (28*k) (40*k) (60*k) q := by
    unfold doubleCarry
    rw [show 28*k + 60*k + 40*k = 28*k + 40*k + 60*k by ac_rfl,
      show 28*k/q + 60*k/q + 40*k/q = 28*k/q + 40*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f10_7_15 {k s : ℕ} (hk : 39062 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (40*k) (28*k+s) (60*k) (58065^k) A B D := by
  refine Sharp.common_of_sweep (x:=40) (y:=28) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (40*k) (28*k) (60*k) q = doubleCarry (28*k) (40*k) (60*k) q := by
    unfold doubleCarry
    rw [show 40*k + 28*k + 60*k = 28*k + 40*k + 60*k by ac_rfl,
      show 40*k/q + 28*k/q + 60*k/q = 28*k/q + 40*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f10_15_7 {k s : ℕ} (hk : 39062 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (40*k) (60*k+s) (28*k) (58065^k) A B D := by
  refine Sharp.common_of_sweep (x:=40) (y:=60) (z:=28) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (40*k) (60*k) (28*k) q = doubleCarry (28*k) (40*k) (60*k) q := by
    unfold doubleCarry
    rw [show 40*k + 60*k + 28*k = 28*k + 40*k + 60*k by ac_rfl,
      show 40*k/q + 60*k/q + 28*k/q = 28*k/q + 40*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f15_7_10 {k s : ℕ} (hk : 39062 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (28*k+s) (40*k) (58065^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=28) (z:=40) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (28*k) (40*k) q = doubleCarry (28*k) (40*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 28*k + 40*k = 28*k + 40*k + 60*k by ac_rfl,
      show 60*k/q + 28*k/q + 40*k/q = 28*k/q + 40*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f15_10_7 {k s : ℕ} (hk : 39062 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (40*k+s) (28*k) (58065^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=40) (z:=28) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (40*k) (28*k) q = doubleCarry (28*k) (40*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 40*k + 28*k = 28*k + 40*k + 60*k by ac_rfl,
      show 60*k/q + 40*k/q + 28*k/q = 28*k/q + 40*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
