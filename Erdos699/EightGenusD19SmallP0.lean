module

public import Erdos699.EightGenusRadix
public import Erdos699.EightGenusVariableLoss

/-! # Degree nineteen with at most twenty-five marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 40000

private def extras5656_00000000 : List Extra :=
  []

private def cert5656_00000000 : Cut.Price.Proof :=
  .done ⟨5660,5660,55440,[-165656,-111200,-91320,-102520,-81944,-65656,-69120,-66300,60188,21076,1124,31652,60188,21076,1124,31652,-2183,0,-1859,-94,-2183,0,-1859,-94,2640,-1540,220],[]⟩

theorem blocked5656_00000000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,6,5,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5656_00000000) (cert:=cert5656_00000000) (by decide +kernel)

private def extras5656_00000001 : List Extra :=
  [.tangent true (13)]

private def cert5656_00000001 : Cut.Price.Proof :=
  .done ⟨200,194,1462,[-5650,-4025,-3135,-3619,-3129,-2245,-2272,-2200,2112,713,279,1022,1989,1258,-93,1232,0,-78,-4,-7,-45,0,0,0,23,-27,3],[(1,6)]⟩

theorem blocked5656_00000001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,6,5,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5656_00000001) (cert:=cert5656_00000001) (by decide +kernel)

private def extras5746_00000000 : List Extra :=
  []

private def cert5746_00000000 : Cut.Price.Proof :=
  .done ⟨31596,31596,379152,[-651744,-454296,-362160,-434496,-337632,-296424,-312996,-300948,199488,69888,-46248,126216,199488,69888,-46248,126216,-4371,0,-8847,-90,0,-2914,-7390,-90,12960,-7560,1080],[]⟩

theorem blocked5746_00000000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5746_00000000) (cert:=cert5746_00000000) (by decide +kernel)

private def extras5746_00000001 : List Extra :=
  [.hit true 7 1,.tangent true (12)]

private def cert5746_00000001 : Cut.Price.Proof :=
  .done ⟨20000,11520,138242,[-260963,-210699,-169235,-201214,-142487,-125438,-133963,-122025,93731,40825,-7824,50427,98111,58432,-13569,59628,0,-1724,-2196,-138,-1729,0,0,0,9798,-4741,940],[(1,8092),(2,388)]⟩

theorem blocked5746_00000001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5746_00000001) (cert:=cert5746_00000001) (by decide +kernel)

private def extras5746_00000002 : List Extra :=
  [.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert5746_00000002 : Cut.Price.Proof :=
  .done ⟨20000,5619,54437,[-199172,-168837,-145151,-150636,-112189,-91256,-94560,-74721,79384,41148,36606,25165,86071,59255,44320,26170,0,-3056,1734,-335,-262,0,0,0,6343,-3190,579],[(1,2717),(2,5239),(3,6424)]⟩

theorem blocked5746_00000002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras5746_00000002) (cert:=cert5746_00000002) (by decide +kernel)

private def extras5746_00000003 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert5746_00000003 : Cut.Price.Proof :=
  .done ⟨2000,775,4758,[-28343,-23695,-19458,-21120,-16008,-12022,-12154,-10784,11468,5559,5135,4316,12227,8114,6274,4558,0,-502,260,-56,-77,0,0,0,623,-286,73],[(1,402),(2,823)]⟩

theorem blocked5746_00000003 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras5746_00000003) (cert:=cert5746_00000003) (by decide +kernel)

private def extras5746_00000010 : List Extra :=
  [.two true (0)]

private def cert5746_00000010 : Cut.Price.Proof :=
  .done ⟨9575,9260,72648,[-248720,-194712,-155620,-186860,-149224,-110536,-110942,-108418,96580,39420,26392,44568,96580,39420,26392,44568,-945,-2837,0,-315,0,-2837,0,0,480,-280,40],[(1,315)]⟩

theorem blocked5746_00000010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras5746_00000010) (cert:=cert5746_00000010) (by decide +kernel)

private def extras5746_00000011 : List Extra :=
  [.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert5746_00000011 : Cut.Price.Proof :=
  .done ⟨2000,590,6425,[-20681,-16609,-14476,-14997,-11133,-9193,-9533,-7670,7588,3918,3358,2419,8369,5870,4284,2485,-439,0,14,-32,0,0,0,0,650,-322,58],[(1,226),(2,623),(3,561)]⟩

theorem blocked5746_00000011 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras5746_00000011) (cert:=cert5746_00000011) (by decide +kernel)

private def extras5746_00000100 : List Extra :=
  [.one true (-1)]

private def cert5746_00000100 : Cut.Price.Proof :=
  .done ⟨200,199,1858,[-5319,-4232,-3227,-3674,-3119,-2340,-2390,-2312,2165,510,364,917,1961,1213,-79,1239,-22,-78,0,-8,0,0,-80,0,33,-33,4],[(1,1)]⟩

theorem blocked5746_00000100 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras5746_00000100) (cert:=cert5746_00000100) (by decide +kernel)

private def extras5746_00010001 : List Extra :=
  [.hit false 7 1,.tangent false (11),.hit true 7 1,.tangent true (11)]

private def cert5746_00010001 : Cut.Price.Proof :=
  .done ⟨34774,9240,110880,[-285252,-247808,-210296,-221940,-162558,-137500,-155844,-101654,114906,81390,26118,52350,114906,81390,26118,52350,-1007,0,0,0,-1007,0,0,0,16776,-9786,1398],[(1,12532),(2,235),(3,12532),(4,235)]⟩

theorem blocked5746_00010001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5746_00010001) (cert:=cert5746_00010001) (by decide +kernel)

private def extras5746_00010002 : List Extra :=
  [.hit false 7 1,.tangent false (10),.hit true 6 0,.hit true 7 1]

private def cert5746_00010002 : Cut.Price.Proof :=
  .done ⟨2000,309,1855,[-16619,-14664,-12161,-12088,-9439,-6884,-7928,-4460,7346,5506,2871,2980,7417,5487,3744,2501,-46,0,0,0,-16,0,0,0,982,-595,78],[(1,802),(2,11),(3,303),(4,575)]⟩

theorem blocked5746_00010002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,1⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras5746_00010002) (cert:=cert5746_00010002) (by decide +kernel)

private def extras5746_00010010 : List Extra :=
  [.hit false 7 1,.tangent false (12),.two true (1),.two true (2)]

private def cert5746_00010010 : Cut.Price.Proof :=
  .done ⟨2000,1182,8878,[-34522,-28386,-22419,-26089,-19813,-15142,-16398,-13722,12924,10022,2214,6603,14506,4225,5499,5354,-129,0,0,0,0,-125,0,0,881,-495,61],[(1,720),(2,30),(3,23),(4,45)]⟩

theorem blocked5746_00010010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,5,7,4,6⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras5746_00010010) (cert:=cert5746_00010010) (by decide +kernel)

private def extras6565_00000000 : List Extra :=
  []

private def cert6565_00000000 : Cut.Price.Proof :=
  .done ⟨1334,1334,8004,[-59528,-33284,-29172,-33332,-26488,-19700,-19500,-19004,21760,4764,6892,10192,21760,4764,6892,10192,-1785,0,-141,-110,0,-1190,454,-110,-168,98,-14],[]⟩

theorem blocked6565_00000000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,5,6,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6565_00000000) (cert:=cert6565_00000000) (by decide +kernel)

private def extras6565_00000001 : List Extra :=
  [.tangent true (14)]

private def cert6565_00000001 : Cut.Price.Proof :=
  .done ⟨200,193,1160,[-7042,-4385,-3608,-4179,-3365,-2438,-2450,-2374,2628,579,597,1153,2482,1217,75,1498,0,-131,33,-12,-80,0,0,0,8,-12,2],[(1,7)]⟩

theorem blocked6565_00000001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,5,6,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6565_00000001) (cert:=cert6565_00000001) (by decide +kernel)

private def extras6565_00000002 : List Extra :=
  []

private def cert6565_00000002 : Cut.Price.Proof :=
  .done ⟨200,200,1200,[-7956,-4713,-3965,-4725,-3684,-2708,-2664,-2604,2926,479,982,1114,2630,1083,1715,880,-268,0,-9,-17,-83,0,0,0,-26,25,2],[]⟩

theorem blocked6565_00000002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,5,6,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6565_00000002) (cert:=cert6565_00000002) (by decide +kernel)

private def extras6565_00000010 : List Extra :=
  [.two true (1),.two true (2)]

private def cert6565_00000010 : Cut.Price.Proof :=
  .done ⟨21713,20068,120408,[-839480,-499408,-447564,-489844,-396116,-298480,-293670,-287518,319400,77808,122444,139604,319400,77808,122444,139604,-22899,-2319,0,-1645,0,-2319,0,0,-3936,2296,-328],[(1,296),(2,1349)]⟩

theorem blocked6565_00000010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,5,6,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6565_00000010) (cert:=cert6565_00000010) (by decide +kernel)

private def extras6565_00010001 : List Extra :=
  [.tangent false (13),.tangent true (13)]

private def cert6565_00010001 : Cut.Price.Proof :=
  .done ⟨4680,4380,28674,[-140672,-85934,-66866,-80670,-63584,-46420,-50446,-47408,44056,26222,-4956,25748,44056,26222,-4956,25748,-1088,0,0,0,-1088,0,0,0,1140,-665,95],[(1,150),(2,150)]⟩

theorem blocked6565_00010001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,5,6,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6565_00010001) (cert:=cert6565_00010001) (by decide +kernel)

private def extras6737_00000000 : List Extra :=
  []

private def cert6737_00000000 : Cut.Price.Proof :=
  .done ⟨1451,1451,17412,[-29436,-23216,-20180,-23836,-18738,-15748,-15801,-15508,10365,3787,2253,5139,10365,3787,2253,5139,-99,-331,0,-36,0,-397,33,-36,60,-35,5],[]⟩

theorem blocked6737_00000000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6737_00000000) (cert:=cert6737_00000000) (by decide +kernel)

private def extras6737_00000001 : List Extra :=
  [.tangent true (12)]

private def cert6737_00000001 : Cut.Price.Proof :=
  .done ⟨200,195,2340,[-4004,-3384,-2951,-3236,-2659,-2195,-2178,-2145,1387,676,360,641,1447,967,172,846,0,-45,1,-4,-27,0,0,0,-7,-7,1],[(1,5)]⟩

theorem blocked6737_00000001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6737_00000001) (cert:=cert6737_00000001) (by decide +kernel)

private def extras6737_00000002 : List Extra :=
  []

private def cert6737_00000002 : Cut.Price.Proof :=
  .done ⟨200,200,2400,[-4022,-3539,-3256,-3452,-2761,-2325,-2298,-2279,1391,805,666,579,1432,992,824,435,0,-43,11,-4,-13,0,0,0,-14,7],[]⟩

theorem blocked6737_00000002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6737_00000002) (cert:=cert6737_00000002) (by decide +kernel)

private def extras6737_00000003 : List Extra :=
  []

private def cert6737_00000003 : Cut.Price.Proof :=
  .done ⟨200,200,2033,[-5539,-4945,-4376,-4517,-3561,-2881,-2916,-2698,2158,1549,829,1018,2181,1605,1293,925,0,-12,-33,-1,-20,0,0,0,181,-101,18],[]⟩

theorem blocked6737_00000003 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras6737_00000003) (cert:=cert6737_00000003) (by decide +kernel)

private def extras6737_00000010 : List Extra :=
  [.two true (2)]

private def cert6737_00000010 : Cut.Price.Proof :=
  .done ⟨145,140,1680,[-2888,-2352,-2156,-2324,-1932,-1624,-1606,-1558,1024,424,508,396,1024,424,508,396,-75,1,0,-5,0,1],[(1,5)]⟩

theorem blocked6737_00000010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6737_00000010) (cert:=cert6737_00000010) (by decide +kernel)

private def extras6737_00000011 : List Extra :=
  []

private def cert6737_00000011 : Cut.Price.Proof :=
  .done ⟨200,200,2400,[-4882,-4493,-3998,-4171,-3165,-2709,-2710,-2571,1895,868,1248,668,1787,1509,1105,551,0,-88,58,-9,0,0,0,0,47,-14,5],[]⟩

theorem blocked6737_00000011 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras6737_00000011) (cert:=cert6737_00000011) (by decide +kernel)

private def extras6737_00000100 : List Extra :=
  [.one true (-1)]

private def cert6737_00000100 : Cut.Price.Proof :=
  .done ⟨200,198,2381,[-5179,-4375,-3599,-3961,-3150,-2597,-2602,-2550,2055,679,643,876,1933,1267,282,1071,-64,-45,0,-8,0,0,-64,0,6,-5,2],[(1,2)]⟩

theorem blocked6737_00000100 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras6737_00000100) (cert:=cert6737_00000100) (by decide +kernel)

private def extras6737_00010001 : List Extra :=
  [.tangent false (12),.tangent true (12)]

private def cert6737_00010001 : Cut.Price.Proof :=
  .done ⟨46970,44516,534192,[-1077184,-938986,-808120,-907760,-712112,-567026,-583826,-560518,405044,287710,62340,260684,405044,287710,62340,260684,-7357,0,0,0,-7357,0,0,0,-9276,5411,-773],[(1,1227),(2,1227)]⟩

theorem blocked6737_00010001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6737_00010001) (cert:=cert6737_00010001) (by decide +kernel)

private def extras6737_00010002 : List Extra :=
  [.tangent false (12)]

private def cert6737_00010002 : Cut.Price.Proof :=
  .done ⟨200,199,2393,[-4874,-4486,-4168,-4307,-3384,-2758,-2948,-2510,1850,1463,1144,788,1827,1426,1177,745,-13,0,0,0,-14,0,0,0,191,-113,16],[(1,1)]⟩

theorem blocked6737_00010002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,1⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6737_00010002) (cert:=cert6737_00010002) (by decide +kernel)

private def extras6737_00010010 : List Extra :=
  [.tangent false (13),.two true (1),.two true (2)]

private def cert6737_00010010 : Cut.Price.Proof :=
  .done ⟨200,192,2301,[-4299,-3921,-3391,-3538,-2837,-2387,-2485,-2272,1496,1241,572,749,1653,735,863,657,-13,0,0,0,0,-12,0,0,67,-38,5],[(1,2),(2,2),(3,4)]⟩

theorem blocked6737_00010010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,7,3,7⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6737_00010010) (cert:=cert6737_00010010) (by decide +kernel)

private def extras7655_00000000 : List Extra :=
  []

private def cert7655_00000000 : Cut.Price.Proof :=
  .done ⟨602040,602040,7224480,[-17859552,-12528480,-10391400,-11338920,-9708888,-7832592,-7938900,-7718100,6521616,2214192,813528,3480264,6521616,2214192,813528,3480264,-356001,0,-134133,-20718,0,-237334,-15466,-20718,93600,-54600,7800],[]⟩

theorem blocked7655_00000000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,7,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7655_00000000) (cert:=cert7655_00000000) (by decide +kernel)

private def extras6655_00000000 : List Extra :=
  []

private def cert6655_00000000 : Cut.Price.Proof :=
  .done ⟨30102,30102,361224,[-627840,-433380,-341244,-407604,-322692,-281484,-298056,-286008,193512,63912,-52224,126216,193512,63912,-52224,126216,-4371,0,-8847,-90,0,-2914,-7390,-90,12960,-7560,1080],[]⟩

theorem blocked6655_00000000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6655_00000000) (cert:=cert6655_00000000) (by decide +kernel)

private def extras6655_00000001 : List Extra :=
  [.tangent true (14)]

private def cert6655_00000001 : Cut.Price.Proof :=
  .done ⟨2000,1942,21788,[-39637,-27908,-21341,-26978,-20663,-17526,-18606,-17840,12193,4338,-3782,7385,11906,6116,-5640,9288,0,-153,-503,-3,-380,0,0,0,788,-429,67],[(1,58)]⟩

theorem blocked6655_00000001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6655_00000001) (cert:=cert6655_00000001) (by decide +kernel)

private def extras6655_00000002 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6655_00000002 : Cut.Price.Proof :=
  .done ⟨20000,11129,130957,[-264226,-197808,-172802,-189750,-155770,-128147,-128393,-118800,86515,31987,26633,37267,88683,49109,46028,28988,0,-4362,1905,-469,-1313,0,0,0,3419,-2133,389],[(1,3598),(2,5274)]⟩

theorem blocked6655_00000002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6655_00000002) (cert:=cert6655_00000002) (by decide +kernel)

private def extras6655_00000003 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6655_00000003 : Cut.Price.Proof :=
  .done ⟨200,112,1265,[-2741,-2043,-1771,-1962,-1603,-1301,-1304,-1208,914,330,286,388,927,523,485,321,0,-46,20,-5,-13,0,0,0,35,-21,4],[(1,27),(2,60)]⟩

theorem blocked6655_00000003 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras6655_00000003) (cert:=cert6655_00000003) (by decide +kernel)

private def extras6655_00000004 : List Extra :=
  []

private def cert6655_00000004 : Cut.Price.Proof :=
  .done ⟨200,200,1200,[-7331,-5518,-4707,-5259,-4219,-3052,-3008,-2878,2920,1139,1518,969,2811,1925,1670,1228,0,-149,89,-15,-33,0,0,0,6,1,3],[]⟩

theorem blocked6655_00000004 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,4⟩) : False :=
  impossible h (ws:=extras6655_00000004) (cert:=cert6655_00000004) (by decide +kernel)

private def extras6655_00000010 : List Extra :=
  [.two true (1)]

private def cert6655_00000010 : Cut.Price.Proof :=
  .done ⟨40957,39640,474150,[-923688,-659520,-579720,-677830,-546632,-449778,-445760,-439170,303284,103758,89162,146346,303284,103758,89162,146346,-11853,-5929,0,-1317,0,-5929,0,0,-2460,1435,-205],[(1,1317)]⟩

theorem blocked6655_00000010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6655_00000010) (cert:=cert6655_00000010) (by decide +kernel)

private def extras6655_00000011 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6655_00000011 : Cut.Price.Proof :=
  .done ⟨2000,716,6427,[-24549,-18963,-16419,-17516,-12987,-10485,-10567,-9315,9105,3638,4294,2825,9714,6910,4883,3054,-739,0,57,-55,0,0,0,0,515,-223,50],[(1,740),(2,543)]⟩

theorem blocked6655_00000011 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras6655_00000011) (cert:=cert6655_00000011) (by decide +kernel)

private def extras6655_00000012 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6655_00000012 : Cut.Price.Proof :=
  .done ⟨2000,701,4958,[-26206,-20012,-17079,-18473,-13620,-10745,-10757,-9493,10150,3795,5006,3311,10447,7532,5197,3406,-865,0,77,-63,0,0,0,0,457,-193,42],[(1,814),(2,485)]⟩

theorem blocked6655_00000012 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,2⟩) : False :=
  impossible h (ws:=extras6655_00000012) (cert:=cert6655_00000012) (by decide +kernel)

private def extras6655_00000020 : List Extra :=
  []

private def cert6655_00000020 : Cut.Price.Proof :=
  .done ⟨200,200,1200,[-6867,-4696,-4050,-4512,-3651,-2645,-2649,-2586,2755,684,1074,1006,2512,1232,1312,845,-161,-32,0,-12,0,-41,0,0,2,-2,3],[]⟩

theorem blocked6655_00000020 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,2,0⟩) : False :=
  impossible h (ws:=extras6655_00000020) (cert:=cert6655_00000020) (by decide +kernel)

private def extras6655_00000100 : List Extra :=
  [.one true (-2)]

private def cert6655_00000100 : Cut.Price.Proof :=
  .done ⟨200,198,1806,[-5774,-4067,-3157,-3646,-2992,-2288,-2388,-2292,2127,759,26,1093,2061,1062,-163,1228,109,-128,0,-4,0,0,-93,0,74,-51,7],[(1,2)]⟩

theorem blocked6655_00000100 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras6655_00000100) (cert:=cert6655_00000100) (by decide +kernel)

private def extras6655_00000101 : List Extra :=
  [.hit true 6 0]

private def cert6655_00000101 : Cut.Price.Proof :=
  .done ⟨200,92,784,[-3173,-2444,-2076,-2253,-1699,-1320,-1350,-1230,1198,522,443,492,1237,875,571,325,-74,0,-6,-5,0,0,0,0,44,-19,4],[(1,108)]⟩

theorem blocked6655_00000101 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨0,1,0,1⟩) : False :=
  impossible h (ws:=extras6655_00000101) (cert:=cert6655_00000101) (by decide +kernel)

private def extras6655_00001000 : List Extra :=
  [.zero true (8),.zero true (9)]

private def cert6655_00001000 : Cut.Price.Proof :=
  .done ⟨53473,50170,301020,[-1930192,-1365780,-1062820,-1210480,-979988,-735952,-726050,-709330,764416,262512,222628,369684,764416,262512,222628,369684,-29217,-15221,0,-3303,-15221,-6000,3500,-500],[(1,1549),(2,1754)]⟩

theorem blocked6655_00001000 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,0⟩ ⟨1,0,0,0⟩) : False :=
  impossible h (ws:=extras6655_00001000) (cert:=cert6655_00001000) (by decide +kernel)

private def extras6655_00010001 : List Extra :=
  [.hit false 7 1,.tangent false (12),.tangent false (13),.hit true 7 1,.tangent true (12),.tangent true (13)]

private def cert6655_00010001 : Cut.Price.Proof :=
  .cut [3,0,0,0,0,-1,0,-1,0,0,-1,1,-1,0,-1,1,0,0,0,0,0,0,-2,0,2,1,2,0,-2,1,0,0,-1,-1,0,0,1] ⟨142724,8569,102828,[-498860,-470364,-308782,-279536,-405940,-247416,26500,-398890,215154,209222,22238,155972,215154,209222,22238,155972,26,0,0,0,26,0,0,0,-330192,192612,-27516],[(3,216),(6,216)]⟩ (
    .cut [9,0,0,0,0,0,0,-2,-1,0,1,2,1,1,-2,-4,0,0,0,0,0,0,1,-1,-1,-2,0,1,4,-2,-1,1,1,1,1,-1,-2] ⟨15304,1111,13332,[-41812,-24538,-28916,-7320,-34618,-16510,-59018,33422,16462,1254,6708,6838,16462,1254,6708,6838,-1081,0,0,0,-1081,0,0,0,68044,-44156,6308],[(0,14202),(2,590),(4,37),(5,590),(7,37)]⟩ (
    .done ⟨16643,1253,15036,[8220,7382,8418,-19402,28276,3966,14324,-24614,-9122,-4184,-12806,-4728,-9122,-4184,-12806,-4728,490,0,0,0,490,0,0,0,-29826,21462,-3066],[(0,13932),(3,681),(4,48),(6,681),(7,48)]⟩))

theorem blocked6655_00010001 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6655_00010001) (cert:=cert6655_00010001) (by decide +kernel)

private def extras6655_00010002 : List Extra :=
  [.hit false 6 1,.hit false 7 1,.tangent false (12),.tangent false (13),.hit true 6 0,.hit true 7 1]

private def cert6655_00010002 : Cut.Price.Proof :=
  .cut [2,0,0,0,0,-1,0,-1,0,0,-1,1,-1,0,-1,1,0,0,0,0,0,0,-2,0,2,1,2,0,-2,1,0,0,-1,-1,0,0,1] ⟨20000,953,11083,[-74807,-71763,-49723,-42711,-59492,-36865,520,-54263,33425,32610,9266,20941,33760,32829,10186,20306,111,0,0,0,156,0,0,0,-44501,25996,-3709],[(2,1164),(3,1),(4,5),(5,278),(6,1482)]⟩ (
    .done ⟨200000,3550,39824,[197806,254135,107344,47581,277963,117352,-233466,341590,-117929,-160324,-11676,-117325,-115379,-158629,351,-124491,-2775,0,0,0,-2090,0,0,0,424604,-247408,35528],[(0,175689),(2,3035),(3,8575),(4,103),(7,9049)]⟩)

theorem blocked6655_00010002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6655_00010002) (cert:=cert6655_00010002) (by decide +kernel)

private def extras6655_00010003 : List Extra :=
  [.hit false 7 1,.tangent false (12),.hit true 6 0,.hit true 7 1]

private def cert6655_00010003 : Cut.Price.Proof :=
  .done ⟨2000,496,4836,[-17991,-14843,-13028,-13169,-10401,-8265,-8802,-5908,6759,5043,2811,2616,7267,5216,3892,2668,-56,0,0,0,-45,0,0,0,911,-540,82],[(1,630),(2,6),(3,117),(4,751)]⟩

theorem blocked6655_00010003 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras6655_00010003) (cert:=cert6655_00010003) (by decide +kernel)

private def extras6655_00010010 : List Extra :=
  [.tangent false (14),.two true (1)]

private def cert6655_00010010 : Cut.Price.Proof :=
  .done ⟨2000,1868,12219,[-57091,-41582,-33850,-39738,-31686,-23526,-23685,-22676,20084,13507,3168,10799,22065,8212,7539,9561,-438,0,0,0,0,-412,0,0,9,1,-4],[(1,44),(2,88)]⟩

theorem blocked6655_00010010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6655_00010010) (cert:=cert6655_00010010) (by decide +kernel)

private def extras6655_00010011 : List Extra :=
  [.hit false 7 1,.tangent false (11),.tangent false (12),.hit true 6 0,.hit true 7 1]

private def cert6655_00010011 : Cut.Price.Proof :=
  .cut [-3,0,0,0,0,1,0,1,0,0,1,-1,1,0,1,-1,0,0,0,0,0,0,2,0,-2,-1,-2,0,2,-1,0,0,1,1,0,0,-1] ⟨204240,92655,833094,[-3205734,-2407146,-2218824,-2323650,-1414938,-1294344,-1877112,-637476,1151280,713316,563064,300720,1127904,811464,644016,190476,-17472,0,0,0,0,0,0,0,643308,-373884,52278],[(1,143366),(3,1134),(4,72704),(5,91900)]⟩ (
    .done ⟨2000,135,1259,[-8396,-7396,-5527,-5074,-5691,-3790,-1373,-4607,3482,3175,1179,1851,3559,3100,1354,1727,3,0,0,0,0,0,0,0,-2908,1701,-242],[(0,1387),(2,220),(3,1),(5,37),(6,219)]⟩)

theorem blocked6655_00010011 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras6655_00010011) (cert:=cert6655_00010011) (by decide +kernel)

private def extras6655_00010100 : List Extra :=
  [.tangent false (13),.one true (-2),.one true (-1)]

private def cert6655_00010100 : Cut.Price.Proof :=
  .done ⟨2000,1913,19965,[-44964,-31957,-23875,-29288,-23430,-18776,-20060,-18654,14928,7418,-5847,10805,14729,6961,-4673,9337,-451,0,0,0,0,0,-796,0,862,-543,71],[(1,74),(2,5),(3,8)]⟩

theorem blocked6655_00010100 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras6655_00010100) (cert:=cert6655_00010100) (by decide +kernel)

private def extras6655_00020002 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert6655_00020002 : Cut.Price.Proof :=
  .done ⟨1425,253,3036,[-11950,-9728,-8638,-8228,-6148,-5198,-6108,-2998,4710,3480,2490,1512,4710,3480,2490,1512,-20,0,0,0,-20,0,0,0,1044,-609,87],[(1,586),(2,586)]⟩

theorem blocked6655_00020002 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,2⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6655_00020002) (cert:=cert6655_00020002) (by decide +kernel)

private def extras6655_00020010 : List Extra :=
  [.hit false 6 0,.hit false 7 1,.two true (2),.two true (3)]

private def cert6655_00020010 : Cut.Price.Proof :=
  .done ⟨2000,711,4758,[-27445,-20709,-17734,-18710,-15717,-11333,-12120,-8745,10847,7381,5990,3632,10914,4008,5708,3572,-95,0,0,0,0,190,0,0,690,-515,46],[(1,389),(2,832),(3,35),(4,34)]⟩

theorem blocked6655_00020010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,0,2⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6655_00020010) (cert:=cert6655_00020010) (by decide +kernel)

private def extras6655_00100010 : List Extra :=
  [.two false (1),.two false (2),.two true (1),.two true (2)]

private def cert6655_00100010 : Cut.Price.Proof :=
  .done ⟨9189,7899,47394,[-310584,-212040,-178386,-196524,-155316,-118026,-115674,-113586,123696,32190,52974,51456,123696,32190,52974,51456,0,-423,0,0,0,-423,0,0,-1908,1113,-159],[(1,8),(2,637),(3,8),(4,637)]⟩

theorem blocked6655_00100010 {μ : GridPt → ℕ}
    (h : Conditions 25 μ ⟨19,6,6,5,5⟩ ⟨0,0,1,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6655_00100010) (cert:=cert6655_00100010) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Nineteen
