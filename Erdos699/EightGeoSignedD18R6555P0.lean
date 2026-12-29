module

public import Erdos699.EightGenusRules

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras6555_00000000 : List Extra :=
  []

private def cert6555_00000000 : Cut.Price.Proof :=
    .done ⟨7890,7890,47340,[-253328,-152540,-135240,-157220,-121832,-93328,-93010,-90670,95104,19828,29032,44296,95104,19828,29032,44296,-5553,-1429,0,-467,-5553,-1429,0,-467,-360,210,-30],[]⟩

theorem blocked6555_00000000 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6555_00000000) (cert:=cert6555_00000000) (by decide +kernel)

private def extras6555_00000001 : List Extra :=
  [.tangent true (13)]

private def cert6555_00000001 : Cut.Price.Proof :=
    .done ⟨2000,1936,15129,[-52768,-33897,-26377,-31932,-24564,-19538,-20280,-19608,17070,6225,516,8482,16335,9747,-2657,11041,615,-903,0,-40,-422,0,0,0,120,-23,12],[(1,64)]⟩

theorem blocked6555_00000001 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6555_00000001) (cert:=cert6555_00000001) (by decide +kernel)

private def extras6555_00000002 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6555_00000002 : Cut.Price.Proof :=
    .done ⟨2000,772,4630,[-28015,-19784,-17668,-18952,-14396,-11034,-10923,-9747,10965,2330,6376,3293,10878,6344,5872,3758,-1667,327,0,-82,-160,0,0,0,323,-131,41],[(1,356),(2,872)]⟩

theorem blocked6555_00000002 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6555_00000002) (cert:=cert6555_00000002) (by decide +kernel)

private def extras6555_00000003 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6555_00000003 : Cut.Price.Proof :=
    .done ⟨200,81,487,[-2949,-2064,-1836,-1969,-1518,-1162,-1149,-1033,1164,240,657,363,1135,634,632,402,-172,32,0,-9,-20,0,0,0,29,-12,4],[(1,25),(2,93)]⟩

theorem blocked6555_00000003 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras6555_00000003) (cert:=cert6555_00000003) (by decide +kernel)

private def extras6555_00000004 : List Extra :=
  []

private def cert6555_00000004 : Cut.Price.Proof :=
    .done ⟨200,200,1200,[-7917,-5694,-5027,-5338,-4044,-3068,-3117,-2733,3175,872,1660,993,3142,1885,1700,1171,-369,53,0,-20,-38,0,0,0,167,-76,19],[]⟩

theorem blocked6555_00000004 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,4⟩) : False :=
  impossible h (ws:=extras6555_00000004) (cert:=cert6555_00000004) (by decide +kernel)

private def extras6555_00000010 : List Extra :=
  [.two true (1),.two true (2)]

private def cert6555_00000010 : Cut.Price.Proof :=
    .done ⟨46227,43530,261180,[-1408648,-841580,-754880,-871100,-676112,-517648,-515210,-502570,530204,101488,172052,242436,530204,101488,172052,242436,-34623,-6539,0,-2697,0,-6539,0,0,-2760,1610,-230],[(1,972),(2,1725)]⟩

theorem blocked6555_00000010 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6555_00000010) (cert:=cert6555_00000010) (by decide +kernel)

private def extras6555_00000011 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6555_00000011 : Cut.Price.Proof :=
    .done ⟨200,84,507,[-2685,-2014,-1696,-1875,-1463,-1081,-1087,-971,1005,354,481,353,1004,743,486,312,-99,10,0,-6,0,0,0,0,44,-21,4],[(1,71),(2,45)]⟩

theorem blocked6555_00000011 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras6555_00000011) (cert:=cert6555_00000011) (by decide +kernel)

private def extras6555_00000012 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert6555_00000012 : Cut.Price.Proof :=
    .done ⟨200,89,534,[-3256,-2477,-2085,-2262,-1718,-1293,-1306,-1186,1268,506,555,454,1276,937,644,486,-89,-1,0,-6,0,0,0,0,48,-21,5],[(1,63),(2,48)]⟩

theorem blocked6555_00000012 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,1,2⟩) : False :=
  impossible h (ws:=extras6555_00000012) (cert:=cert6555_00000012) (by decide +kernel)

private def extras6555_00000020 : List Extra :=
  []

private def cert6555_00000020 : Cut.Price.Proof :=
    .done ⟨200,200,1200,[-6782,-4496,-4123,-4475,-3558,-2668,-2603,-2565,2579,820,1123,990,2604,1172,1251,939,-187,-10,0,-13,0,-46,0,0,-41,23],[]⟩

theorem blocked6555_00000020 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,2,0⟩) : False :=
  impossible h (ws:=extras6555_00000020) (cert:=cert6555_00000020) (by decide +kernel)

private def extras6555_00000100 : List Extra :=
  [.one true (-2)]

private def cert6555_00000100 : Cut.Price.Proof :=
    .done ⟨200,198,1188,[-6137,-4213,-3187,-3888,-2947,-2243,-2339,-2255,2355,689,292,1075,2198,1212,-136,1412,13,-95,0,-7,0,0,-100,0,0,10],[(1,2)]⟩

theorem blocked6555_00000100 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras6555_00000100) (cert:=cert6555_00000100) (by decide +kernel)

private def extras6555_00000101 : List Extra :=
  [.hit true 6 0]

private def cert6555_00000101 : Cut.Price.Proof :=
    .done ⟨200,106,638,[-3279,-2456,-2069,-2290,-1803,-1333,-1325,-1225,1223,435,575,459,1206,896,583,382,-110,7,0,-7,0,0,0,0,26,-12,2],[(1,94)]⟩

theorem blocked6555_00000101 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,1,0,1⟩) : False :=
  impossible h (ws:=extras6555_00000101) (cert:=cert6555_00000101) (by decide +kernel)

private def extras6555_00001000 : List Extra :=
  [.zero true (9),.zero true (10)]

private def cert6555_00001000 : Cut.Price.Proof :=
    .done ⟨12259,11650,69900,[-406156,-259720,-218740,-253480,-197204,-151456,-151880,-147610,156478,49926,37654,76422,156478,49926,37654,76422,-3681,-4253,0,-609,-4253,480,-280,40],[(1,301),(2,308)]⟩

theorem blocked6555_00001000 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,0⟩ ⟨1,0,0,0⟩) : False :=
  impossible h (ws:=extras6555_00001000) (cert:=cert6555_00001000) (by decide +kernel)

private def extras6555_00010001 : List Extra :=
  [.tangent false (11),.tangent false (13),.hit false 7 1,.tangent true (11),.tangent true (13),.hit true 7 1]

private def cert6555_00010001 : Cut.Price.Proof :=
    .cut [3,0,0,0,0,-1,0,-1,0,0,-1,1,-1,0,-1,1,0,0,0,0,0,0,-2,0,2,1,2,0,-2,1,0,0,-1,-1,0,0,1] ⟨18980,1000,6000,[-70912,-64450,-41780,-37520,-55688,-32092,4190,-52140,31456,29982,2748,22284,31456,29982,2748,22284,1,0,0,0,1,0,0,0,-44100,25725,-3675],[(1,47),(4,47)]⟩ (
    .done ⟨72041,3871,23226,[43240,81870,33624,-2746,87614,34984,-97534,107284,-37104,-59078,-15836,-36212,-37104,-59078,-15836,-36212,-1503,0,0,0,-1503,0,0,0,154644,-90209,12887],[(0,66012),(3,107),(4,972),(6,107),(7,972)]⟩)

theorem blocked6555_00010001 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6555_00010001) (cert:=cert6555_00010001) (by decide +kernel)

private def extras6555_00010002 : List Extra :=
  [.tangent false (11),.tangent false (12),.hit false 6 1,.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert6555_00010002 : Cut.Price.Proof :=
    .cut [2,0,0,0,0,-1,0,-1,0,0,-1,1,-1,0,-1,1,0,0,0,0,0,0,-2,0,2,1,2,0,-2,1,0,0,-1,-1,0,0,1] ⟨2000,141,847,[-10262,-9191,-6654,-6092,-7415,-4610,-1073,-6012,4614,4174,1334,2679,4519,4007,1660,2374,1,0,0,0,-4,0,0,0,-4281,2492,-357],[(1,3),(4,260),(5,6),(6,236)]⟩ (
    .done ⟨2000,44,266,[1446,2109,718,73,2469,973,-2495,3206,-910,-1412,19,-1061,-890,-1392,129,-1139,-31,0,0,0,-24,0,0,0,4184,-2437,350],[(0,1725),(3,1),(4,29),(5,97),(7,104)]⟩)

theorem blocked6555_00010002 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6555_00010002) (cert:=cert6555_00010002) (by decide +kernel)

private def extras6555_00010003 : List Extra :=
  [.tangent false (13),.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert6555_00010003 : Cut.Price.Proof :=
    .done ⟨2000,668,4009,[-25927,-19300,-17159,-17939,-14073,-10573,-10980,-8754,9391,6744,4321,3516,9855,7250,5527,3809,-136,0,0,0,-65,0,0,0,402,-239,35],[(1,7),(2,335),(3,357),(4,632)]⟩

theorem blocked6555_00010003 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras6555_00010003) (cert:=cert6555_00010003) (by decide +kernel)

private def extras6555_00010010 : List Extra :=
  [.tangent false (13),.two true (1)]

private def cert6555_00010010 : Cut.Price.Proof :=
    .done ⟨200,185,1108,[-5634,-3959,-3211,-3756,-2867,-2245,-2288,-2165,2039,1309,179,1261,2118,753,607,855,-46,0,0,0,0,-41,0,0,0,11,-1],[(1,6),(2,10)]⟩

theorem blocked6555_00010010 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6555_00010010) (cert:=cert6555_00010010) (by decide +kernel)

private def extras6555_00010011 : List Extra :=
  [.tangent false (11),.tangent false (12),.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert6555_00010011 : Cut.Price.Proof :=
    .done ⟨206017,39362,236172,[-1785098,-1433022,-1240580,-1233636,-963534,-732926,-829720,-486848,738938,532998,311566,276422,731264,544572,361336,207420,-7301,0,0,0,0,0,0,0,89700,-54212,6416],[(1,122),(2,513),(3,80648),(4,45080),(5,40292)]⟩

theorem blocked6555_00010011 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,1⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras6555_00010011) (cert:=cert6555_00010011) (by decide +kernel)

private def extras6555_00010100 : List Extra :=
  [.tangent false (13),.one true (-1)]

private def cert6555_00010100 : Cut.Price.Proof :=
    .done ⟨200,191,1146,[-5962,-3853,-3044,-3652,-2867,-2100,-2257,-2123,2024,1198,-95,1151,2028,1106,-35,1122,-50,0,0,0,0,0,-80,0,50,-24,4],[(1,6),(2,3)]⟩

theorem blocked6555_00010100 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,1⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras6555_00010100) (cert:=cert6555_00010100) (by decide +kernel)

private def extras6555_00020002 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert6555_00020002 : Cut.Price.Proof :=
    .done ⟨191,55,330,[-1884,-1458,-1300,-1376,-1020,-808,-894,-594,722,508,390,238,722,508,390,238,-8,0,0,0,-8,0,0,0,84,-49,7],[(1,68),(2,68)]⟩

theorem blocked6555_00020002 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,2⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras6555_00020002) (cert:=cert6555_00020002) (by decide +kernel)

private def extras6555_00020010 : List Extra :=
  [.hit false 6 0,.hit false 7 1,.two true (2),.two true (3)]

private def cert6555_00020010 : Cut.Price.Proof :=
    .done ⟨2000,1090,6540,[-34828,-24813,-22738,-24671,-18118,-14381,-15415,-12695,12600,7468,7416,4552,13509,3643,8721,4479,-255,0,0,0,0,301,0,0,506,-268,25],[(1,4),(2,821),(3,8),(4,76)]⟩

theorem blocked6555_00020010 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,0,2⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6555_00020010) (cert:=cert6555_00020010) (by decide +kernel)

private def extras6555_00100010 : List Extra :=
  [.two false (2),.two true (2)]

private def cert6555_00100010 : Cut.Price.Proof :=
    .done ⟨19551,16933,101598,[-661730,-391246,-356166,-385246,-312860,-237838,-233274,-228994,246200,59466,103154,103832,246200,59466,103154,103832,0,-831,0,0,0,-831,0,0,-3756,2191,-313],[(1,1309),(2,1309)]⟩

theorem blocked6555_00100010 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,6,5,5,5⟩ ⟨0,0,1,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras6555_00100010) (cert:=cert6555_00100010) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
