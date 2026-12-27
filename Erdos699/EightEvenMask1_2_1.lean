module

public import Erdos699.SevenSharpSplit
public import Erdos699.EightEarlyAPOddWindow
public import Erdos699.EightEarlyAPOddGain
public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6

/-!
# Common divisor for direction (1, 2, 1)

The floor estimates use 240 rational frequencies and end at
1228800. The coefficient bound applies at every index from 75500.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.EvenCarry1_2_1
open Erdos699.Seven.Analytic

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 1000000000

def pos : List Rated := [
    ⟨1,3,999999999,103872⟩,
    ⟨1,7,1000000001,183982⟩,
    ⟨1,11,1000000001,226717⟩,
    ⟨1,18,1000000008,273280⟩,
    ⟨1,19,1000000001,278392⟩,
    ⟨1,23,1000000003,296456⟩,
    ⟨1,27,999999999,311616⟩,
    ⟨1,31,1000000015,324678⟩,
    ⟨1,42,2000000016,353390⟩,
    ⟨1,43,1000000002,355615⟩,
    ⟨1,47,1000000012,364025⟩,
    ⟨1,59,1000000027,385524⟩,
    ⟨1,63,2000000016,391727⟩,
    ⟨1,66,1999999980,396125⟩,
    ⟨1,67,999999991,397547⟩,
    ⟨1,71,999999997,403029⟩,
    ⟨1,79,1000000012,413124⟩,
    ⟨1,83,1000000019,417794⟩,
    ⟨1,98,1000000036,433501⟩,
    ⟨1,99,1999999980,434461⟩,
    ⟨1,103,1000000014,438206⟩,
    ⟨1,107,999999958,441808⟩,
    ⟨1,114,2000000040,447800⟩,
    ⟨1,127,1000000032,458010⟩,
    ⟨1,131,1000000028,460942⟩,
    ⟨1,138,2000000052,465864⟩,
    ⟨1,139,1000000055,466546⟩,
    ⟨1,147,1999999974,471837⟩,
    ⟨1,151,1000000067,474376⟩,
    ⟨1,154,2000000002,476236⟩,
    ⟨1,162,1000000080,481024⟩,
    ⟨1,163,999999947,481606⟩,
    ⟨1,167,1000000008,483898⟩,
    ⟨1,171,1999999926,486136⟩,
    ⟨1,179,999999968,490459⟩,
    ⟨1,186,1999999968,494086⟩,
    ⟨1,191,999999982,496594⟩,
    ⟨1,199,1000000074,500473⟩,
    ⟨1,207,2000000052,504200⟩,
    ⟨1,211,999999896,506009⟩,
    ⟨1,223,1000000015,511239⟩,
    ⟨1,227,999999922,512920⟩,
    ⟨1,231,3999999927,514572⟩,
    ⟨1,239,999999900,517791⟩,
    ⟨1,242,999999902,518970⟩,
    ⟨1,243,999999918,519360⟩,
    ⟨1,251,1000000064,522423⟩,
    ⟨1,258,2000000004,525023⟩,
    ⟨1,263,999999903,526838⟩,
    ⟨1,266,2000000002,527910⟩,
    ⟨1,271,1000000027,529671⟩,
    ⟨1,279,2000000061,532422⟩,
    ⟨1,282,2000000118,533433⟩,
    ⟨1,283,1000000027,533768⟩,
    ⟨1,307,1000000003,541464⟩,
    ⟨1,311,999999974,542688⟩,
    ⟨1,322,1999999960,545974⟩,
    ⟨1,344,1000000088,552223⟩,
    ⟨1,347,999999868,553044⟩,
    ⟨1,354,2000000172,554932⟩,
    ⟨1,365,1999999980,557826⟩,
    ⟨1,369,999999963,558856⟩,
    ⟨1,384,1000000128,562624⟩,
    ⟨1,400,3819871600,566483⟩,
    ⟨1,421,1373091500,571321⟩,
    ⟨1,425,2256140550,572215⟩,
    ⟨1,429,2370767685,573101⟩,
    ⟨1,434,670170648,574197⟩,
    ⟨1,443,454968088,576137⟩,
    ⟨1,475,999999925,582731⟩,
    ⟨1,480,999999840,583721⟩,
    ⟨1,485,1999999835,584701⟩,
    ⟨1,510,999999840,589453⟩,
    ⟨1,531,1370768004,593269⟩,
    ⟨1,542,999999756,595207⟩,
    ⟨1,547,891236946,596075⟩,
    ⟨1,570,182451870,599970⟩,
    ⟨1,600,1000000200,604819⟩,
    ⟨1,606,3999999960,605760⟩,
    ⟨1,631,999999966,609582⟩,
    ⟨1,644,3098251800,611510⟩,
    ⟨1,650,1000000300,612387⟩,
    ⟨1,657,223389855,613400⟩,
    ⟨1,663,1000000248,614260⟩,
    ⟨1,670,1370767740,615253⟩,
    ⟨1,705,2999999895,620067⟩,
    ⟨1,712,2000000168,621001⟩,
    ⟨1,734,1000000132,623878⟩,
    ⟨1,742,98251930,624903⟩,
    ⟨1,749,901748064,625791⟩,
    ⟨1,757,2000000056,626796⟩,
    ⟨1,765,1999999935,627790⟩,
    ⟨1,804,1999999848,632491⟩,
    ⟨1,837,446780556,636294⟩,
    ⟨1,872,1444456664,640167⟩,
    ⟨1,881,479530943,641138⟩,
    ⟨1,890,288891330,642099⟩,
    ⟨1,908,5307590512,643992⟩,
    ⟨1,927,1967249736,645950⟩,
    ⟨1,936,1032750576,646864⟩,
    ⟨1,946,999999572,647868⟩,
    ⟨1,995,49126135,652643⟩,
    ⟨1,1005,1809360795,653589⟩,
    ⟨1,1015,1098251315,654525⟩,
    ⟨1,1025,1594157900,655452⟩,
    ⟨1,1046,3819871710,657369⟩,
    ⟨1,1068,1000000440,659337⟩,
    ⟨1,1079,1329829735,660306⟩,
    ⟨1,1112,338016864,663154⟩,
    ⟨1,1123,2000000112,664085⟩,
    ⟨1,1170,942686550,667962⟩,
    ⟨1,1181,223389693,668846⟩,
    ⟨1,1230,1999999680,672690⟩,
    ⟨1,1243,1819871328,673684⟩,
    ⟨1,1281,364904379,676531⟩,
    ⟨1,1307,2885372410,678431⟩,
    ⟨1,1361,3000000582,682259⟩,
    ⟨1,1403,999999474,685132⟩,
    ⟨1,1432,999999968,687067⟩,
    ⟨1,1447,999999995,688052⟩,
    ⟨1,1476,727483500,689928⟩,
    ⟨1,1491,3272515386,690884⟩,
    ⟨1,1569,180127476,695705⟩,
    ⟨1,1585,1549679860,696665⟩,
    ⟨1,1633,3370768381,699485⟩,
    ⟨1,1650,1378956150,700465⟩]

def neg : List Rated := [
    ⟨1,2,6,65536⟩,
    ⟨1,4,1000000000,131072⟩,
    ⟨1,6,1000000002,169408⟩,
    ⟨1,9,999999999,207744⟩,
    ⟨1,14,999999994,249518⟩,
    ⟨1,21,1999999995,287854⟩,
    ⟨1,22,999999990,292253⟩,
    ⟨1,33,2000000013,330589⟩,
    ⟨1,38,999999982,343928⟩,
    ⟨1,46,999999980,361992⟩,
    ⟨1,49,999999987,367965⟩,
    ⟨1,54,1000000026,377152⟩,
    ⟨1,57,1999999983,382264⟩,
    ⟨1,62,999999984,390214⟩,
    ⟨1,69,1999999983,400328⟩,
    ⟨1,77,2000000002,410700⟩,
    ⟨1,81,999999999,415488⟩,
    ⟨1,86,1000000002,421151⟩,
    ⟨1,93,1999999968,428550⟩,
    ⟨1,94,1000000012,429561⟩,
    ⟨1,118,999999968,451060⟩,
    ⟨1,121,1000000023,453434⟩,
    ⟨1,126,2000000016,457263⟩,
    ⟨1,129,2000000004,459487⟩,
    ⟨1,133,2000000002,462374⟩,
    ⟨1,134,1000000058,463083⟩,
    ⟨1,141,1999999977,467897⟩,
    ⟨1,142,1000000068,468565⟩,
    ⟨1,158,1000000012,478660⟩,
    ⟨1,161,1999999960,480438⟩,
    ⟨1,166,999999936,483330⟩,
    ⟨1,177,1999999995,489396⟩,
    ⟨1,189,2000000079,495599⟩,
    ⟨1,198,1999999980,499997⟩,
    ⟨1,201,2000000049,501419⟩,
    ⟨1,206,1000000014,503742⟩,
    ⟨1,209,2000000002,505109⟩,
    ⟨1,213,1999999923,506901⟩,
    ⟨1,214,999999958,507344⟩,
    ⟨1,217,2000000030,508661⟩,
    ⟨1,237,2000000103,516996⟩,
    ⟨1,249,2000000121,521666⟩,
    ⟨1,253,1999999914,523173⟩,
    ⟨1,254,1000000032,523546⟩,
    ⟨1,262,1000000028,526478⟩,
    ⟨1,278,999999916,532082⟩,
    ⟨1,294,1999999974,537373⟩,
    ⟨1,297,2000000079,538333⟩,
    ⟨1,301,1999999918,539598⟩,
    ⟨1,302,999999916,539912⟩,
    ⟨1,309,2000000028,542078⟩,
    ⟨1,321,2000000130,545680⟩,
    ⟨1,326,1000000110,547142⟩,
    ⟨1,329,1999999883,548008⟩,
    ⟨1,340,4000000040,551117⟩,
    ⟨1,358,999999968,555995⟩,
    ⟨1,392,223390216,564573⟩,
    ⟨1,396,776609856,565533⟩,
    ⟨1,408,2000000088,568356⟩,
    ⟨1,417,1819871817,570419⟩,
    ⟨1,438,2223390054,575064⟩,
    ⟨1,452,1901748416,578039⟩,
    ⟨1,456,405842280,578872⟩,
    ⟨1,461,3594157918,579903⟩,
    ⟨1,466,1000000118,580923⟩,
    ⟨1,470,1000000200,581731⟩,
    ⟨1,490,727483890,585671⟩,
    ⟨1,495,272515815,586631⟩,
    ⟨1,515,1999999925,590376⟩,
    ⟨1,526,1000000166,592374⟩,
    ⟨1,536,1370768008,594155⟩,
    ⟨1,553,3891237035,597107⟩,
    ⟨1,576,1182451968,600960⟩,
    ⟨1,588,999999840,602909⟩,
    ⟨1,637,2256140614,610477⟩,
    ⟨1,677,98251656,616235⟩,
    ⟨1,684,594157968,617208⟩,
    ⟨1,691,3100575735,618171⟩,
    ⟨1,698,1643283950,619124⟩,
    ⟨1,719,1999999879,621926⟩,
    ⟨1,727,4999999933,622972⟩,
    ⟨1,780,2000000340,629625⟩,
    ⟨1,788,776609460,630590⟩,
    ⟨1,796,4043262100,631545⟩,
    ⟨1,812,999999924,633427⟩,
    ⟨1,846,2256140718,637305⟩,
    ⟨1,855,370768185,638306⟩,
    ⟨1,863,114627112,639186⟩,
    ⟨1,917,3405841621,644925⟩,
    ⟨1,955,999999600,648764⟩,
    ⟨1,965,2842111245,649749⟩,
    ⟨1,975,2454968100,650723⟩,
    ⟨1,985,223390120,651688⟩,
    ⟨1,1036,899424120,656461⟩,
    ⟨1,1057,2356715739,658358⟩,
    ⟨1,1090,667846270,661265⟩,
    ⟨1,1101,1999999530,662214⟩,
    ⟨1,1135,405841950,665090⟩,
    ⟨1,1146,1370767272,666002⟩,
    ⟨1,1193,2043261837,669802⟩,
    ⟨1,1255,1373091735,674592⟩,
    ⟨1,1268,1999999916,675567⟩,
    ⟨1,1294,885372916,677486⟩,
    ⟨1,1321,1479530568,679438⟩,
    ⟨1,1334,1114627702,680364⟩,
    ⟨1,1348,735671000,681351⟩,
    ⟨1,1375,1000000375,683226⟩,
    ⟨1,1389,1661982948,684184⟩,
    ⟨1,1461,1000000443,688962⟩,
    ⟨1,1506,1999999626,691831⟩,
    ⟨1,1522,776609632,692830⟩,
    ⟨1,1537,1223390520,693757⟩,
    ⟨1,1553,1198827479,694736⟩,
    ⟨1,1617,1463155386,698555⟩]

def tail : List Tail := ⟨9600,174225712955⟩ :: [
    ⟨62,10⟩,
    ⟨63,22⟩,
    ⟨92,16⟩,
    ⟨93,46⟩,
    ⟨98,36⟩,
    ⟨118,13⟩,
    ⟨119,1⟩,
    ⟨126,15⟩,
    ⟨127,32⟩,
    ⟨131,13⟩,
    ⟨139,27⟩,
    ⟨140,1⟩,
    ⟨141,34⟩,
    ⟨155,2⟩,
    ⟨161,22⟩,
    ⟨162,54⟩,
    ⟨166,5⟩,
    ⟨167,8⟩,
    ⟨168,19⟩,
    ⟨310,7⟩,
    ⟨354,44⟩,
    ⟨398,14⟩,
    ⟨1149,1336⟩,
    ⟨1150,17⟩,
    ⟨1170,760234681⟩,
    ⟨1857,784795491⟩,
    ⟨1860,17⟩,
    ⟨1862,69⟩,
    ⟨1863,72⟩,
    ⟨1905,32749339⟩,
    ⟨1909,1000000016⟩,
    ⟨1910,376⟩,
    ⟨1969,594157820⟩,
    ⟨1990,765⟩,
    ⟨1991,1⟩,
    ⟨2021,147⟩,
    ⟨2136,224⟩,
    ⟨2201,536⟩,
    ⟨2205,615⟩,
    ⟨2209,89⟩,
    ⟨5369,569593157⟩,
    ⟨5371,19⟩,
    ⟨5373,2000000067⟩,
    ⟨5376,1000000143⟩,
    ⟨5377,2000000028⟩,
    ⟨5382,2000000066⟩,
    ⟨5383,1⟩,
    ⟨5385,999999993⟩,
    ⟨5405,866675050⟩,
    ⟨8561,545031987⟩]

def early : List Tail := [
    ⟨62,10⟩,
    ⟨63,22⟩,
    ⟨92,16⟩,
    ⟨93,46⟩,
    ⟨98,36⟩,
    ⟨118,13⟩,
    ⟨119,1⟩,
    ⟨126,15⟩,
    ⟨127,32⟩,
    ⟨131,13⟩,
    ⟨139,27⟩,
    ⟨140,1⟩,
    ⟨141,34⟩,
    ⟨155,2⟩,
    ⟨161,22⟩,
    ⟨162,54⟩,
    ⟨166,5⟩,
    ⟨167,8⟩,
    ⟨168,19⟩,
    ⟨310,7⟩,
    ⟨354,44⟩,
    ⟨398,14⟩,
    ⟨1149,1336⟩,
    ⟨1150,17⟩,
    ⟨1170,760234681⟩,
    ⟨1857,784795491⟩,
    ⟨1860,17⟩,
    ⟨1862,69⟩,
    ⟨1863,72⟩,
    ⟨1905,32749339⟩,
    ⟨1909,1000000016⟩,
    ⟨1910,376⟩,
    ⟨1969,594157820⟩,
    ⟨1990,765⟩,
    ⟨1991,1⟩,
    ⟨2021,147⟩,
    ⟨2136,224⟩,
    ⟨2201,536⟩,
    ⟨2205,615⟩,
    ⟨2209,89⟩,
    ⟨5369,569593157⟩,
    ⟨5371,19⟩,
    ⟨5373,2000000067⟩,
    ⟨5376,1000000143⟩,
    ⟨5377,2000000028⟩,
    ⟨5382,2000000066⟩,
    ⟨5383,1⟩,
    ⟨5385,999999993⟩,
    ⟨5405,866675050⟩,
    ⟨8561,545031987⟩]
def late : List Tail := [
    ⟨9932,1706460764⟩,
    ⟨10028,391790134⟩,
    ⟨10040,2667846762⟩,
    ⟨10456,525151601⟩,
    ⟨10484,36254164⟩,
    ⟨10624,1295900300⟩,
    ⟨11608,1264329036⟩,
    ⟨11612,3333333160⟩,
    ⟨13628,520469256⟩,
    ⟨13660,1211698694⟩,
    ⟨16400,2200005938⟩,
    ⟨16420,88883764⟩,
    ⟨16432,3223389884⟩,
    ⟨26160,1658844343⟩,
    ⟨39984,4317001763⟩,
    ⟨41312,275671392⟩,
    ⟨46352,2299983933⟩,
    ⟨48496,3710413276⟩,
    ⟨49264,3315106181⟩,
    ⟨81760,4088731695⟩,
    ⟨98400,41231653⟩,
    ⟨104640,2915787345⟩,
    ⟨112768,558542507⟩,
    ⟨153728,2655632357⟩,
    ⟨153984,5748186721⟩,
    ⟨155328,3935029680⟩,
    ⟨162112,481885848⟩,
    ⟨166784,1614644787⟩,
    ⟨172992,2019561248⟩,
    ⟨185216,200793669⟩,
    ⟨193984,6745833589⟩,
    ⟨307456,782691999⟩,
    ⟨307584,188680094⟩,
    ⟨307968,1002309080⟩,
    ⟨308608,1275551343⟩,
    ⟨308736,9098616802⟩,
    ⟨309632,3302059078⟩,
    ⟨344320,7884494693⟩,
    ⟨614656,1259638705⟩,
    ⟨614912,18292568722⟩,
    ⟨619008,3648691683⟩,
    ⟨620032,2827611942⟩,
    ⟨627200,1730556515⟩,
    ⟨870656,74584414⟩,
    ⟨1077760,1972534400⟩,
    ⟨1228800,42683485478⟩]

def axes : List (ℕ × ℕ) := [
    ⟨1,1⟩]

private theorem posFinal : Sharp.ratedOK 360 75500 pos := by
  decide +kernel

private theorem posOK : Sharp.ratedOK 360 75500 pos :=
  posFinal

private theorem negFinal : Sharp.ratedOK 360 75500 neg := by
  decide +kernel

private theorem negOK : Sharp.ratedOK 360 75500 neg :=
  negFinal

theorem upper : Sharp.budget pos neg (early ++ late) 360 1000000000 641230809753313664 75500 27 (4/5) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    posOK, negOK, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ready :
    Mask.prep (raw pos) (raw neg) tail 45 90 45 1000000000 axes = true := by
  decide +kernel

private theorem rates :
    Fast6.ready (raw pos) (raw neg) 1463040435 178803496055 1650 = true := by
  decide +kernel

private theorem win1_1_0 :
    Mask.window (raw pos) (raw neg) tail 45 90 45 1000000000 39 1 1 0 9601 178803496055 24 1650 = true := by
  decide +kernel

private theorem lower : Mask.verified (raw pos) (raw neg) tail 45 90 45 1000000000 = true :=
  Mask.of_windows ready
    (Mask.cons (Mask.window_sound rates win1_1_0)
      Mask.nil)

private theorem posRate1 :
    Bands.exactRates ((raw pos).take 1) = true := by
  decide +kernel

private theorem negRate2 :
    Bands.exactRates ((raw neg).take 2) = true := by
  decide +kernel

private theorem rates0 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 1 2)
      (Bands.reduced (raw neg) (raw pos) 2 1) 1213040432 177886829386 1650 = true := by
  decide +kernel

private theorem band0_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 1 2)
      (Bands.reduced (raw neg) (raw pos) 2 1) (early ++ late)
      (((raw neg).take 2).map Term.w).sum 39 4 2400 4800 1213040432 177886829386 23 1650 = true := by
  decide +kernel

private theorem segment0 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 9600 19200 :=
  (Bands.prune (j:=1) (k:=2) (s:=2400) (t:=4800) (u:=4)
      (by decide) (l:=9600) (h:=19200) rfl rfl posRate1 negRate2
      (Fast6.endpoints rates0 band0_0))

private theorem posRate2 :
    Bands.exactRates ((raw pos).take 2) = true := by
  decide +kernel

private theorem negRate3 :
    Bands.exactRates ((raw neg).take 3) = true := by
  decide +kernel

private theorem rates1 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) 1046373765 176863019861 1650 = true := by
  decide +kernel

private theorem band1_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 2 3)
      (Bands.reduced (raw neg) (raw pos) 3 2) (early ++ late)
      (((raw neg).take 3).map Term.w).sum 39 8 2400 4800 1046373765 176863019861 23 1650 = true := by
  decide +kernel

private theorem segment1 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 19200 38400 :=
  (Bands.prune (j:=2) (k:=3) (s:=2400) (t:=4800) (u:=8)
      (by decide) (l:=19200) (h:=38400) rfl rfl posRate2 negRate3
      (Fast6.endpoints rates1 band1_0))

private theorem posRate3 :
    Bands.exactRates ((raw pos).take 3) = true := by
  decide +kernel

private theorem negRate5 :
    Bands.exactRates ((raw neg).take 5) = true := by
  decide +kernel

private theorem rates2 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 3 5)
      (Bands.reduced (raw neg) (raw pos) 5 3) 895940868 175803496054 1650 = true := by
  decide +kernel

private theorem band2_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 3 5)
      (Bands.reduced (raw neg) (raw pos) 5 3) (early ++ late)
      (((raw neg).take 5).map Term.w).sum 39 16 2400 4800 895940868 175803496054 23 1650 = true := by
  decide +kernel

private theorem segment2 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 38400 76800 :=
  (Bands.prune (j:=3) (k:=5) (s:=2400) (t:=4800) (u:=16)
      (by decide) (l:=38400) (h:=76800) rfl rfl posRate3 negRate5
      (Fast6.endpoints rates2 band2_0))

private theorem posRate8 :
    Bands.exactRates ((raw pos).take 8) = true := by
  decide +kernel

private theorem negRate7 :
    Bands.exactRates ((raw neg).take 7) = true := by
  decide +kernel

private theorem rates3 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 8 7)
      (Bands.reduced (raw neg) (raw pos) 7 8) 723141443 170851657101 1650 = true := by
  decide +kernel

private theorem band3_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 8 7)
      (Bands.reduced (raw neg) (raw pos) 7 8) (early ++ late)
      (((raw neg).take 7).map Term.w).sum 40 32 2400 4800 723141443 170851657101 23 1650 = true := by
  decide +kernel

private theorem segment3 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 76800 153600 :=
  (Bands.prune (j:=8) (k:=7) (s:=2400) (t:=4800) (u:=32)
      (by decide) (l:=76800) (h:=153600) rfl rfl posRate8 negRate7
      (Fast6.endpoints rates3 band3_0))

private theorem posRate13 :
    Bands.exactRates ((raw pos).take 13) = true := by
  decide +kernel

private theorem negRate14 :
    Bands.exactRates ((raw neg).take 14) = true := by
  decide +kernel

private theorem rates4 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 13 14)
      (Bands.reduced (raw neg) (raw pos) 14 13) 534133727 163803495955 1650 = true := by
  decide +kernel

private theorem band4_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 13 14)
      (Bands.reduced (raw neg) (raw pos) 14 13) (early ++ late)
      (((raw neg).take 14).map Term.w).sum 41 64 2400 4800 534133727 163803495955 23 1650 = true := by
  decide +kernel

private theorem segment4 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 153600 307200 :=
  (Bands.prune (j:=13) (k:=14) (s:=2400) (t:=4800) (u:=64)
      (by decide) (l:=153600) (h:=307200) rfl rfl posRate13 negRate14
      (Fast6.endpoints rates4 band4_0))

private theorem posRate24 :
    Bands.exactRates ((raw pos).take 24) = true := by
  decide +kernel

private theorem negRate23 :
    Bands.exactRates ((raw neg).take 23) = true := by
  decide +kernel

private theorem rates5 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 24 23)
      (Bands.reduced (raw neg) (raw pos) 23 24) 380648182 149808908192 1650 = true := by
  decide +kernel

private theorem band5_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 24 23)
      (Bands.reduced (raw neg) (raw pos) 23 24) (early ++ late)
      (((raw neg).take 23).map Term.w).sum 42 128 2400 4800 380648182 149808908192 23 1650 = true := by
  decide +kernel

private theorem segment5 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 307200 614400 :=
  (Bands.prune (j:=24) (k:=23) (s:=2400) (t:=4800) (u:=128)
      (by decide) (l:=307200) (h:=614400) rfl rfl posRate24 negRate23
      (Fast6.endpoints rates5 band5_0))

private theorem posRate47 :
    Bands.exactRates ((raw pos).take 47) = true := by
  decide +kernel

private theorem negRate44 :
    Bands.exactRates ((raw neg).take 44) = true := by
  decide +kernel

private theorem rates6 :
    Fast6.ready (Bands.reduced (raw pos) (raw neg) 47 44)
      (Bands.reduced (raw neg) (raw pos) 44 47) 199086179 117803496169 1650 = true := by
  decide +kernel

private theorem band6_0 :
    Fast6.band (Bands.reduced (raw pos) (raw neg) 47 44)
      (Bands.reduced (raw neg) (raw pos) 44 47) (early ++ late)
      (((raw neg).take 44).map Term.w).sum 43 256 2400 4800 199086179 117803496169 23 1650 = true := by
  decide +kernel

private theorem segment6 :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 614400 1228800 :=
  (Bands.prune (j:=47) (k:=44) (s:=2400) (t:=4800) (u:=256)
      (by decide) (l:=614400) (h:=1228800) rfl rfl posRate47 negRate44
      (Fast6.endpoints rates6 band6_0))

private theorem middle :
    Bands.Band (raw pos) (raw neg) (early ++ late) 0 9600 1228800 :=
  (Bands.join
      (Bands.join
      segment0
      (Bands.join
      segment1
      segment2))
      (Bands.join
      (Bands.join
      segment3
      segment4)
      (Bands.join
      segment5
      segment6)))

theorem checked {r q : ℕ} (hq : 1 < q) :
    floors (raw pos) (360*r) q ≤ floors (raw neg) (360*r) q + costs (early ++ late) (360*r) q +
      1000000000 * Mask.hit 45 90 45 (360*r) q :=
  Mask.full (E:=early) (F:=late) (N:=360*r) (q:=q) (x:=45) (y:=90) (z:=45)
    lower middle (by decide +kernel) (by decide +kernel) hq

end Erdos699.Peaks.Eight.AP.Interval.EvenCarry1_2_1
