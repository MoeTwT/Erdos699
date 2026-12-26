module

public import Erdos699.SevenSharpSplit
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (3, 10, 12)

The floor estimates use 311 rational frequencies and end at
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
    ⟨1,2,9999996,65536⟩,
    ⟨1,7,9999997,183982⟩,
    ⟨12,125,10000000,221565⟩,
    ⟨1,15,10000005,256041⟩,
    ⟨4,75,9999975,277139⟩,
    ⟨12,275,10000100,296112⟩,
    ⟨1,27,9999990,311616⟩,
    ⟨1,29,10000012,318372⟩,
    ⟨1,31,10000011,324678⟩,
    ⟨1,33,9999990,330589⟩,
    ⟨12,425,9999825,337271⟩,
    ⟨1,37,9999990,341406⟩,
    ⟨1,39,9999990,346384⟩,
    ⟨1,41,9999982,351112⟩,
    ⟨4,175,10000025,357250⟩,
    ⟨1,47,10000002,364025⟩,
    ⟨12,575,9999825,365851⟩,
    ⟨1,52,10000016,373584⟩,
    ⟨2,105,9999990,374488⟩,
    ⟨1,56,9999976,380590⟩,
    ⟨1,57,10000023,382264⟩,
    ⟨12,725,9999925,387768⟩,
    ⟨1,65,9999990,394681⟩,
    ⟨2,135,9999990,398250⟩,
    ⟨1,70,9999990,401688⟩,
    ⟨1,72,10000008,404352⟩,
    ⟨1,79,9999978,413124⟩,
    ⟨1,83,10000006,417794⟩,
    ⟨1,84,10000032,418926⟩,
    ⟨12,1025,9999900,420508⟩,
    ⟨1,89,10000040,424393⟩,
    ⟨1,90,9999990,425450⟩,
    ⟨1,95,9999985,430562⟩,
    ⟨1,97,10000021,432531⟩,
    ⟨2,195,9999990,433017⟩,
    ⟨12,1175,10000425,433421⟩,
    ⟨1,102,9999978,437284⟩,
    ⟨1,107,10000006,441808⟩,
    ⟨12,1325,9999775,444780⟩,
    ⟨2,225,9999900,446547⟩,
    ⟨1,115,10000055,448626⟩,
    ⟨4,475,10000175,451659⟩,
    ⟨12,1475,10000500,454920⟩,
    ⟨1,125,10000000,456509⟩,
    ⟨1,126,9999990,457263⟩,
    ⟨1,127,9999980,458010⟩,
    ⟨2,255,10000080,458381⟩,
    ⟨1,129,9999951,459487⟩,
    ⟨1,130,9999990,460217⟩,
    ⟨1,131,10000016,460942⟩,
    ⟨1,132,10000056,461661⟩,
    ⟨1,137,10000041,465176⟩,
    ⟨1,139,9999938,466546⟩,
    ⟨1,140,10000060,467224⟩,
    ⟨2,285,19999875,468898⟩,
    ⟨1,147,9999969,471837⟩,
    ⟨12,1775,10000350,472425⟩,
    ⟨1,149,9999986,473115⟩,
    ⟨1,152,9999928,475000⟩,
    ⟨4,625,10000000,477607⟩,
    ⟨1,157,9999958,478060⟩,
    ⟨2,325,9999925,481315⟩,
    ⟨4,675,10000125,484884⟩,
    ⟨1,170,10000080,485581⟩,
    ⟨1,172,10000080,486687⟩,
    ⟨2,345,10000170,486962⟩,
    ⟨12,2075,9999425,487190⟩,
    ⟨1,177,9999969,489396⟩,
    ⟨1,179,10000014,490459⟩,
    ⟨1,181,10000069,491509⟩,
    ⟨1,182,9999990,492030⟩,
    ⟨1,183,10000035,492548⟩,
    ⟨12,2225,9999150,493789⟩,
    ⟨1,187,10000012,494593⟩,
    ⟨1,190,10000080,496098⟩,
    ⟨1,191,9999996,496594⟩,
    ⟨4,775,9999825,497945⟩,
    ⟨1,196,9999920,499037⟩,
    ⟨1,197,9999917,499518⟩,
    ⟨1,199,9999949,500473⟩,
    ⟨1,207,9999963,504200⟩,
    ⟨3,625,10000000,504807⟩,
    ⟨1,219,9999978,509528⟩,
    ⟨1,222,9999990,510814⟩,
    ⟨1,228,10000080,513336⟩,
    ⟨1,231,19999980,514572⟩,
    ⟨1,234,19999980,515792⟩,
    ⟨1,237,9999978,516996⟩,
    ⟨1,247,10000042,520904⟩,
    ⟨1,264,10000056,527197⟩,
    ⟨1,268,9999884,528619⟩,
    ⟨1,275,10000100,531057⟩,
    ⟨1,307,9999911,541464⟩,
    ⟨1,311,29999993,542688⟩,
    ⟨1,324,9999936,546560⟩,
    ⟨1,333,9999990,549150⟩,
    ⟨1,352,9999968,554397⟩,
    ⟨1,371,9999934,559367⟩,
    ⟨1,397,10000033,565771⟩,
    ⟨1,403,10000042,567190⟩,
    ⟨1,408,10000080,568356⟩,
    ⟨1,414,19999926,569736⟩,
    ⟨1,431,10000062,573541⟩,
    ⟨1,443,9999839,576137⟩,
    ⟨1,461,17314699,579903⟩,
    ⟨1,494,4389684,586440⟩,
    ⟨1,521,10000074,591471⟩,
    ⟨1,536,49999688,594155⟩,
    ⟨1,573,19999992,600466⟩,
    ⟨1,589,10000042,603070⟩,
    ⟨1,605,20000090,605604⟩,
    ⟨1,639,9999711,610774⟩,
    ⟨1,648,13546440,612096⟩,
    ⟨1,657,24029118,613400⟩,
    ⟨1,666,2424240,614686⟩,
    ⟨1,703,2023937,619798⟩,
    ⟨1,732,19999704,623620⟩,
    ⟨1,752,20000192,626169⟩,
    ⟨1,762,9999726,627418⟩,
    ⟨1,805,20000225,632608⟩,
    ⟨1,850,24032900,637751⟩,
    ⟨1,861,8150226,638967⟩,
    ⟨1,885,20924940,641566⟩,
    ⟨1,947,30000013,647968⟩,
    ⟨1,960,10000320,649257⟩,
    ⟨1,973,9407937,650529⟩,
    ⟨1,987,10592484,651880⟩,
    ⟨1,1014,16793868,654432⟩,
    ⟨1,1028,56074316,655728⟩,
    ⟨1,1042,6593776,657007⟩,
    ⟨1,1085,6683600,660830⟩,
    ⟨1,1100,40000400,662129⟩,
    ⟨1,1115,16206525,663409⟩,
    ⟨1,1193,9999726,669802⟩,
    ⟨1,1226,13349914,672382⟩,
    ⟨1,1260,7066080,674968⟩,
    ⟨1,1277,38509212,676236⟩,
    ⟨1,1312,20000128,678792⟩,
    ⟨1,1348,3316080,681351⟩,
    ⟨1,1385,22684915,683912⟩,
    ⟨1,1404,7314840,685200⟩,
    ⟨1,1423,17976759,686471⟩,
    ⟨1,1503,19731384,691642⟩,
    ⟨1,1565,24941405,695464⟩,
    ⟨1,1586,30628832,696724⟩,
    ⟨1,1652,17048640,700579⟩,
    ⟨1,1698,20000742,703176⟩,
    ⟨1,1744,10000096,705703⟩,
    ⟨1,1792,26390784,708270⟩,
    ⟨1,1842,15970140,710872⟩,
    ⟨1,1867,48200339,712147⟩,
    ⟨1,1918,889952,714695⟩,
    ⟨1,1998,2593404,718559⟩,
    ⟨1,2081,86465550,722407⟩,
    ⟨1,2109,19468179,723671⟩,
    ⟨1,2138,26695068,724962⟩,
    ⟨1,2168,17482752,726279⟩,
    ⟨1,2258,29999788,730125⟩,
    ⟨1,2320,27988480,732686⟩,
    ⟨1,2416,21166576,736520⟩,
    ⟨1,2483,14202760,739106⟩,
    ⟨1,2517,20000082,740392⟩,
    ⟨1,2693,99999169,746782⟩,
    ⟨1,2730,3999450,748072⟩]

private def neg : List Rated := [
    ⟨12,25,10000000,69395⟩,
    ⟨2,15,10000005,190505⟩,
    ⟨1,10,10000000,217705⟩,
    ⟨1,14,10000004,249518⟩,
    ⟨1,18,10000008,273280⟩,
    ⟨1,21,9999990,287854⟩,
    ⟨1,26,9999990,308048⟩,
    ⟨1,28,10000004,315054⟩,
    ⟨4,125,10000000,325437⟩,
    ⟨2,65,9999990,329145⟩,
    ⟨1,34,10000012,333411⟩,
    ⟨1,35,9999990,336152⟩,
    ⟨1,38,10000004,343928⟩,
    ⟨3,125,10000000,352637⟩,
    ⟨1,44,10000012,357789⟩,
    ⟨1,46,9999986,361992⟩,
    ⟨2,95,9999985,365026⟩,
    ⟨1,48,9999984,366016⟩,
    ⟨12,625,10000000,373735⟩,
    ⟨4,225,9999900,381011⟩,
    ⟨2,115,10000055,383090⟩,
    ⟨1,58,10000012,383908⟩,
    ⟨1,62,9999980,390214⟩,
    ⟨1,66,9999990,396125⟩,
    ⟨2,145,10000070,405006⟩,
    ⟨1,74,9999990,406942⟩,
    ⟨1,75,9999975,408211⟩,
    ⟨1,78,9999990,411920⟩,
    ⟨1,82,9999982,416648⟩,
    ⟨1,86,9999994,421151⟩,
    ⟨2,175,10000025,422786⟩,
    ⟨3,275,10000100,427184⟩,
    ⟨1,93,10000011,428550⟩,
    ⟨1,94,20000004,429561⟩,
    ⟨1,98,10000018,433501⟩,
    ⟨4,425,9999825,441143⟩,
    ⟨2,215,10000080,442249⟩,
    ⟨1,111,9999990,445278⟩,
    ⟨12,1375,19999375,448282⟩,
    ⟨1,117,9999990,450256⟩,
    ⟨1,118,10000028,451060⟩,
    ⟨1,119,10000046,451858⟩,
    ⟨2,245,9999920,454599⟩,
    ⟨1,123,10000023,454984⟩,
    ⟨1,128,10000000,458752⟩,
    ⟨4,525,19999875,461122⟩,
    ⟨2,265,10000040,462018⟩,
    ⟨1,134,10000018,463083⟩,
    ⟨1,135,19999980,463786⟩,
    ⟨2,275,10000100,465521⟩,
    ⟨3,425,9999825,468343⟩,
    ⟨1,142,10000066,468565⟩,
    ⟨1,146,9999978,471192⟩,
    ⟨2,295,9999910,472158⟩,
    ⟨1,148,10000064,472478⟩,
    ⟨1,155,9999980,476848⟩,
    ⟨2,315,9999990,478360⟩,
    ⟨1,158,9999978,478660⟩,
    ⟨1,161,10000032,480438⟩,
    ⟨1,165,9999990,482759⟩,
    ⟨1,166,10000006,483330⟩,
    ⟨1,168,10000032,484462⟩,
    ⟨1,171,10000080,486136⟩,
    ⟨12,2125,20000500,489441⟩,
    ⟨1,178,20000080,489929⟩,
    ⟨4,725,9999925,491640⟩,
    ⟨2,365,9999905,492290⟩,
    ⟨1,185,9999990,493576⟩,
    ⟨3,575,9999825,496923⟩,
    ⟨1,194,20000042,498067⟩,
    ⟨1,195,19999980,498553⟩,
    ⟨2,395,9999820,499758⟩,
    ⟨1,203,19999966,502355⟩,
    ⟨1,205,9999900,503282⟩,
    ⟨4,825,19999650,503857⟩,
    ⟨2,415,9999840,504428⟩,
    ⟨1,216,20000088,508224⟩,
    ⟨1,241,10000054,518579⟩,
    ⟨1,244,10000096,519748⟩,
    ⟨1,254,29999940,523546⟩,
    ⟨1,257,19999997,524656⟩,
    ⟨1,261,9999954,526116⟩,
    ⟨1,283,10000088,533768⟩,
    ⟨1,299,20000110,538968⟩,
    ⟨1,316,19999956,544196⟩,
    ⟨1,329,9999955,548008⟩,
    ⟨1,342,10000080,551672⟩,
    ⟨1,382,19999992,562130⟩,
    ⟨1,392,9999920,564573⟩,
    ⟨1,420,11491200,571096⟩,
    ⟨1,425,28509000,572215⟩,
    ⟨1,455,19999980,578664⟩,
    ⟨1,468,7314840,581328⟩,
    ⟨1,487,14389389,585090⟩,
    ⟨1,507,10000068,588896⟩,
    ⟨1,514,9999870,590192⟩,
    ⟨1,543,9999888,595382⟩,
    ⟨1,550,20000200,596593⟩,
    ⟨1,566,20000176,599304⟩,
    ⟨1,622,30000304,608224⟩,
    ⟨1,630,9999990,609432⟩,
    ⟨1,684,2023956,617208⟩,
    ⟨1,693,59999940,618444⟩,
    ⟨1,712,10000040,621001⟩,
    ⟨1,742,19999868,624903⟩,
    ⟨1,783,20000169,629988⟩,
    ⟨1,816,3441072,633892⟩,
    ⟨1,827,9472458,635158⟩,
    ⟨1,838,10194270,636407⟩,
    ⟨1,873,10000215,640276⟩,
    ⟨1,897,9999756,642840⟩,
    ⟨1,909,9999909,644096⟩,
    ⟨1,922,27315172,645439⟩,
    ⟨1,934,22684992,646661⟩,
    ⟨1,1000,30000000,653117⟩,
    ⟨1,1056,40000224,658269⟩,
    ⟨1,1070,62352110,659514⟩,
    ⟨1,1145,19999715,665919⟩,
    ⟨1,1177,30000553,668526⟩,
    ⟨1,1209,9999639,671062⟩,
    ⟨1,1243,8924740,673684⟩,
    ⟨1,1294,1243534,677486⟩,
    ⟨1,1330,52072160,680080⟩,
    ⟨1,1366,7976074,682606⟩,
    ⟨1,1443,9999990,687790⟩,
    ⟨1,1482,4167384,690312⟩,
    ⟨1,1523,2869332,692892⟩,
    ⟨1,1544,17989144,694187⟩,
    ⟨1,1608,59137416,698027⟩,
    ⟨1,1630,29957770,699312⟩,
    ⟨1,1675,3631400,701886⟩,
    ⟨1,1721,3674335,704448⟩,
    ⟨1,1768,30924088,706995⟩,
    ⟨1,1817,39354403,709580⟩,
    ⟨1,1892,12095556,713404⟩,
    ⟨1,1945,12953700,716017⟩,
    ⟨1,1971,9640161,717272⟩,
    ⟨1,2025,4242375,719828⟩,
    ⟨1,2053,69660343,721126⟩,
    ⟨1,2197,35576021,727536⟩,
    ⟨1,2227,50630845,728818⟩,
    ⟨1,2288,9154288,731373⟩,
    ⟨1,2384,10000880,735259⟩,
    ⟨1,2449,5520046,737802⟩,
    ⟨1,2586,60059850,742949⟩,
    ⟨1,2621,14955426,744220⟩,
    ⟨1,2657,30350911,745510⟩]

private def tail : List Tail := ⟨7500,2255950069⟩ :: [
    ⟨22,648⟩,
    ⟨2458,9997913⟩,
    ⟨2937,38702992⟩,
    ⟨7500,136847918⟩]

private def early : List Tail := [
    ⟨22,648⟩,
    ⟨2458,9997913⟩,
    ⟨2937,38702992⟩,
    ⟨7500,136847918⟩]
private def late : List Tail := [
    ⟨11540,83768833⟩,
    ⟨19885,59893379⟩,
    ⟨30165,167293793⟩,
    ⟨60810,237504245⟩,
    ⟨120000,1521940348⟩]

private def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩,
    ⟨25,12⟩,
    ⟨5,2⟩]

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

private theorem upper : Sharp.budget pos neg (early ++ late) 125 10000000 605 40000 25 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Packed.ready (raw pos) (raw neg) tail 15 50 60 10000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 19797436 2333269116 2730 = true := by
  decide +kernel

private theorem win1_1_0 :
    Fast6.window (raw pos) (raw neg) tail 15 50 60 10000000 37 1 1 0 7501 2333269116 25 2730 = true := by
  decide +kernel

private theorem win25_12_0 :
    Fast6.window (raw pos) (raw neg) tail 15 50 60 10000000 43 25 12 0 3601 2333269116 27 2730 = true := by
  decide +kernel

private theorem win5_2_0 :
    Fast6.window (raw pos) (raw neg) tail 15 50 60 10000000 37 5 2 0 3001 2333269116 24 2730 = true := by
  decide +kernel

private theorem lower : test (raw pos) (raw neg) tail 15 50 60 10000000 = true :=
  Packed.of_windows ready
    (Packed.cons (Fast6.window_sound rates win1_1_0)
      (Packed.cons (Fast6.window_sound rates win25_12_0)
      (Packed.cons (Fast6.window_sound rates win5_2_0)
      Packed.nil)))

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate1 :
    Bands.exactRates ((raw neg).take 1) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 14997436 2323469118 2730 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 37 4 1875 3750 14997436 2323469118 24 2730 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 7500 15000 :=
  (Bands.prune (j:=1) (k:=1) (s:=1875) (t:=3750) (u:=4)
      (by decide) (l:=7500) (h:=15000) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates0 band0_0))

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) 14997436 2323469118 2730 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 1)
      (Bands.reduced (raw neg) (raw pos) 1 1) (early ++ late)
      (((raw neg).take 1).map Term.w).sum 38 5 3000 6000 14997436 2323469118 24 2730 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 15000 30000 :=
  (Bands.prune (j:=1) (k:=1) (s:=3000) (t:=6000) (u:=5)
      (by decide) (l:=15000) (h:=30000) rfl rfl posRate1 negRate1
      (Fast6.endpoints rates1 band1_0))

private theorem posRate4 :
    Bands.exactRates ((raw pos).take 4) = true := by
  decide +kernel

private theorem negRate4 :
    Bands.exactRates ((raw neg).take 4) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 4 4)
      (Bands.reduced (raw neg) (raw pos) 4 4) 11949816 2293476734 2730 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 4 4)
      (Bands.reduced (raw neg) (raw pos) 4 4) (early ++ late)
      (((raw neg).take 4).map Term.w).sum 39 15 2000 4000 11949816 2293476734 24 2730 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 30000 60000 :=
  (Bands.prune (j:=4) (k:=4) (s:=2000) (t:=4000) (u:=15)
      (by decide) (l:=30000) (h:=60000) rfl rfl posRate4 negRate4
      (Fast6.endpoints rates2 band2_0))

private theorem posRate8 :
    Bands.exactRates ((raw pos).take 8) = true := by
  decide +kernel

private theorem negRate8 :
    Bands.exactRates ((raw neg).take 8) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 8 8)
      (Bands.reduced (raw neg) (raw pos) 8 8) 10176312 2253388051 2730 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 8 8)
      (Bands.reduced (raw neg) (raw pos) 8 8) (early ++ late)
      (((raw neg).take 8).map Term.w).sum 40 30 2000 4000 10176312 2253388051 24 2730 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 60000 120000 :=
  (Bands.prune (j:=8) (k:=8) (s:=2000) (t:=4000) (u:=30)
      (by decide) (l:=60000) (h:=120000) rfl rfl posRate8 negRate8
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

theorem f3_10_12 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (15*k) (50*k+s) (60*k) (605^k) A B D := by
  refine Sharp.common_of_sweep (x:=15) (y:=50) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f3_12_10 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (15*k) (60*k+s) (50*k) (605^k) A B D := by
  refine Sharp.common_of_sweep (x:=15) (y:=60) (z:=50) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (15*k) (60*k) (50*k) q = doubleCarry (15*k) (50*k) (60*k) q := by
    unfold doubleCarry
    rw [show 15*k + 60*k + 50*k = 15*k + 50*k + 60*k by ac_rfl,
      show 15*k/q + 60*k/q + 50*k/q = 15*k/q + 50*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f10_3_12 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (50*k) (15*k+s) (60*k) (605^k) A B D := by
  refine Sharp.common_of_sweep (x:=50) (y:=15) (z:=60) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (50*k) (15*k) (60*k) q = doubleCarry (15*k) (50*k) (60*k) q := by
    unfold doubleCarry
    rw [show 50*k + 15*k + 60*k = 15*k + 50*k + 60*k by ac_rfl,
      show 50*k/q + 15*k/q + 60*k/q = 15*k/q + 50*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f10_12_3 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (50*k) (60*k+s) (15*k) (605^k) A B D := by
  refine Sharp.common_of_sweep (x:=50) (y:=60) (z:=15) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (50*k) (60*k) (15*k) q = doubleCarry (15*k) (50*k) (60*k) q := by
    unfold doubleCarry
    rw [show 50*k + 60*k + 15*k = 15*k + 50*k + 60*k by ac_rfl,
      show 50*k/q + 60*k/q + 15*k/q = 15*k/q + 50*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f12_3_10 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (15*k+s) (50*k) (605^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=15) (z:=50) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (15*k) (50*k) q = doubleCarry (15*k) (50*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 15*k + 50*k = 15*k + 50*k + 60*k by ac_rfl,
      show 60*k/q + 15*k/q + 50*k/q = 15*k/q + 50*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

theorem f12_10_3 {k s : ℕ} (hk : 40000 ≤ k) (hs : s ≤ 1) (A B D : ℤ) :
    Pade.Slot.common (60*k) (50*k+s) (15*k) (605^k) A B D := by
  refine Sharp.common_of_sweep (x:=60) (y:=50) (z:=15) Sharp.sharp upper hk hs ?_ A B D
  intro q hq
  have he : doubleCarry (60*k) (50*k) (15*k) q = doubleCarry (15*k) (50*k) (60*k) q := by
    unfold doubleCarry
    rw [show 60*k + 50*k + 15*k = 15*k + 50*k + 60*k by ac_rfl,
      show 60*k/q + 50*k/q + 15*k/q = 15*k/q + 50*k/q + 60*k/q by ac_rfl]
  rw [he]
  exact Bands.full (E:=early) (F:=late) lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Fourteen.Factors
