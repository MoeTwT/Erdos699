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

private def extras5646_00000000 : List Extra :=
  []

private def cert5646_00000000 : Cut.Price.Proof :=
    .done ⟨1545,1545,16260,[-31778,-23570,-18730,-22450,-17652,-14838,-15600,-14990,11254,3938,-1658,6846,11254,3938,-1658,6846,982,-874,0,-12,982,-874,0,-12,600,-350,50],[]⟩

theorem blocked5646_00000000 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5646_00000000) (cert:=cert5646_00000000) (by decide +kernel)

private def extras5646_00000001 : List Extra :=
  [.hit false 7 1,.tangent true (10),.tangent true (11),.tangent true (12),.hit true 6 1,.hit true 7 1]

private def cert5646_00000001 : Cut.Price.Proof :=
    .cut [-7,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨2000,91,546,[5288,-388,676,2653,-5132,977,5116,-2336,-2913,5609,-2778,-393,-2921,2374,-3371,-1422,2879,-700,0,151,362,0,0,0,-4265,2056,-318],[(4,2),(5,9),(6,52)]⟩ (
    .cut [7,0,0,0,-1,1,0,1,-1,1,-2,-2,-2,1,1,1,1,0,0,0,0,0,3,1,-1,-1,-1,-1,1,-1,1,-2,2,0,0,-2,-2] ⟨2000,137,824,[-12348,-5103,-5047,-7662,1312,-3837,-8148,-337,5807,-4591,3641,1479,5718,-417,3818,2837,-3017,666,0,-164,-389,0,0,0,4348,-2088,329],[(4,5),(7,167)]⟩ (
    .cut [-19,0,1,-1,-3,0,2,-2,0,2,-2,0,2,1,-1,-2,0,1,-1,0,0,0,3,0,-2,-1,0,0,3,0,-2,0,3,2,2,-1,-1] ⟨2000,174,1045,[-17113,-11906,-6096,-7185,-6839,-5551,-10273,-1422,8156,8607,-17182,14579,7912,217,4180,2998,6844,-3342,0,167,-491,0,0,0,5679,-3514,491],[(1,162),(4,1),(5,6),(8,186)]⟩ (
    .done ⟨20000,683,5929,[72910,45360,6437,10065,21933,16953,54109,-12644,-39257,-62721,154437,-112133,-37750,16927,-28356,-10277,-59559,27947,0,-1563,3699,0,0,0,-44512,27935,-3839],[(0,16735),(1,756),(4,656),(5,8),(9,1163)]⟩)))

theorem blocked5646_00000001 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5646_00000001) (cert:=cert5646_00000001) (by decide +kernel)

private def extras5646_00000002 : List Extra :=
  [.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert5646_00000002 : Cut.Price.Proof :=
    .done ⟨2000,451,2704,[-19377,-15990,-13637,-14008,-10711,-8160,-8653,-6132,8305,4141,4150,2642,8368,6246,4266,3083,-503,44,0,-29,-11,0,0,0,683,-375,59],[(1,465),(2,436),(3,648)]⟩

theorem blocked5646_00000002 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras5646_00000002) (cert:=cert5646_00000002) (by decide +kernel)

private def extras5646_00000003 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert5646_00000003 : Cut.Price.Proof :=
    .done ⟨200,92,549,[-3237,-2644,-2253,-2415,-1835,-1386,-1413,-1287,1354,612,645,505,1334,1001,686,535,-79,-3,0,-6,-2,0,0,0,66,-27,8],[(1,31),(2,78)]⟩

theorem blocked5646_00000003 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras5646_00000003) (cert:=cert5646_00000003) (by decide +kernel)

private def extras5646_00000010 : List Extra :=
  [.two true (1),.two true (2)]

private def cert5646_00000010 : Cut.Price.Proof :=
    .done ⟨200,190,1137,[-5485,-3996,-3244,-3676,-3127,-2294,-2237,-2196,2077,917,541,1045,2271,613,804,1019,-49,-50,0,-8,0,-29,0,0,-35,8,-2],[(1,5),(2,5)]⟩

theorem blocked5646_00000010 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras5646_00000010) (cert:=cert5646_00000010) (by decide +kernel)

private def extras5646_00000011 : List Extra :=
  [.hit true 6 0,.hit true 7 1]

private def cert5646_00000011 : Cut.Price.Proof :=
    .done ⟨2000,687,4119,[-26289,-20020,-17005,-18432,-13609,-10486,-10544,-9258,10257,3828,5140,3231,10539,7739,5322,3609,-1086,150,0,-63,0,0,0,0,500,-212,49],[(1,742),(2,572)]⟩

theorem blocked5646_00000011 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras5646_00000011) (cert:=cert5646_00000011) (by decide +kernel)

private def extras5646_00000100 : List Extra :=
  [.one true (-2)]

private def cert5646_00000100 : Cut.Price.Proof :=
    .done ⟨200,198,1187,[-6155,-4580,-3570,-4162,-3215,-2460,-2475,-2402,2542,756,531,1127,2426,1414,168,1412,-56,-74,0,-10,0,0,-89,0,19,-7,3],[(1,2)]⟩

theorem blocked5646_00000100 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras5646_00000100) (cert:=cert5646_00000100) (by decide +kernel)

private def extras5646_00010001 : List Extra :=
  [.tangent false (10),.tangent false (12),.hit false 7 1,.tangent true (10),.tangent true (12),.hit true 7 1]

private def cert5646_00010001 : Cut.Price.Proof :=
    .cut [2,0,0,0,0,-1,0,-1,0,0,-1,1,-1,0,-1,1,0,0,0,0,0,0,-2,0,2,1,2,0,-2,1,0,0,-1,-1,0,0,1] ⟨3632,378,2268,[-25452,-22924,-17468,-16200,-17312,-11408,-5486,-12418,11592,9936,3956,5708,11592,9936,3956,5708,-17,0,0,0,-17,0,0,0,-7248,4228,-604],[(1,7),(3,964),(4,7),(6,964)]⟩ (
    .done ⟨100146,2136,12816,[99632,127568,53020,18254,141704,61102,-126490,173938,-56224,-79846,-5036,-58568,-56224,-79846,-5036,-58568,-1315,0,0,0,-1315,0,0,0,221388,-129143,18449],[(0,92092),(3,59),(4,2900),(6,59),(7,2900)]⟩)

theorem blocked5646_00010001 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5646_00010001) (cert:=cert5646_00010001) (by decide +kernel)

private def extras5646_00010002 : List Extra :=
  [.tangent false (10),.hit false 7 1,.hit true 6 0,.hit true 7 1]

private def cert5646_00010002 : Cut.Price.Proof :=
    .done ⟨2000,336,2016,[-15369,-13090,-11366,-11441,-8397,-6575,-7473,-4170,6568,5024,2963,2255,6785,4880,3624,2352,-38,0,0,0,-35,0,0,0,898,-510,73],[(1,6),(2,765),(3,187),(4,706)]⟩

theorem blocked5646_00010002 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,1⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras5646_00010002) (cert:=cert5646_00010002) (by decide +kernel)

private def extras5646_00010010 : List Extra :=
  [.tangent false (11),.hit false 7 1,.two true (2)]

private def cert5646_00010010 : Cut.Price.Proof :=
    .done ⟨2000,1063,6378,[-36580,-27423,-22907,-25586,-19031,-14916,-16061,-13048,13695,9983,4210,6388,14380,5646,6693,4728,-153,0,0,0,0,32,0,0,918,-508,63],[(1,27),(2,837),(3,73)]⟩

theorem blocked5646_00010010 {μ : GridPt → ℕ} (h : Conditions 25 μ ⟨18,5,6,4,6⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras5646_00010010) (cert:=cert5646_00010010) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
