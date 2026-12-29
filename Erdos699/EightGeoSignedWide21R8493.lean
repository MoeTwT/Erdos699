module

public import Erdos699.EightGenusRules
public import Erdos699.EightGenusLosses

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full21
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras8493_00000000 : List Extra :=
  []

private def cert8493_00000000 : Cut.Price.Proof :=
    .done ⟨2521,0,0,[-1680,1386,2130,198,144,280,216,147,840,-2895,2604,-939,840,-2895,2604,-939,-1092,353,0,-35,-1092,353,0,-35,-36,21,-3],[]⟩

theorem blocked8493_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras8493_00000000) (cert:=cert8493_00000000) (by decide +kernel)

private def extras8493_00000001 : List Extra :=
  [.tangent true (19)]

private def cert8493_00000001 : Cut.Price.Proof :=
    .done ⟨200,193,0,[-14663,-4729,-1431,-6148,-4820,-3236,-3261,-2884,5754,-3575,5982,187,5434,-757,1666,2261,-1969,535,0,-70,-405,0,0,0,5,7,4],[(1,7)]⟩

theorem blocked8493_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras8493_00000001) (cert:=cert8493_00000001) (by decide +kernel)

private def extras8493_00000002 : List Extra :=
  []

private def cert8493_00000002 : Cut.Price.Proof :=
    .done ⟨200,200,0,[-14675,-4872,-1709,-6263,-4956,-3321,-3273,-3176,5857,-3199,5270,470,5218,-844,3634,1273,-1723,421,0,-64,-338,0,0,0,-144,100,-8],[]⟩

theorem blocked8493_00000002 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras8493_00000002) (cert:=cert8493_00000002) (by decide +kernel)

private def extras8493_00000003 : List Extra :=
  []

private def cert8493_00000003 : Cut.Price.Proof :=
    .done ⟨200,200,0,[-15493,-5048,-1631,-6557,-5116,-3443,-3415,-3238,6203,-3620,5773,310,5690,-1069,4073,1380,-1914,481,0,-70,-398,0,0,0,-107,82,-5],[]⟩

theorem blocked8493_00000003 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,3⟩) : False :=
  impossible h (ws:=extras8493_00000003) (cert:=cert8493_00000003) (by decide +kernel)

private def extras8493_00000010 : List Extra :=
  [.two true (4),.two true (5)]

private def cert8493_00000010 : Cut.Price.Proof :=
    .done ⟨200,104,0,[-13403,185,4277,-3683,-2878,-1924,-2034,-1757,5725,-8807,10179,-1911,5811,-7960,8674,-1104,-3668,1139,0,-117,0,874,0,0,28,-12,3],[(1,27),(2,69)]⟩

theorem blocked8493_00000010 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras8493_00000010) (cert:=cert8493_00000010) (by decide +kernel)

private def extras8493_00000011 : List Extra :=
  []

private def cert8493_00000011 : Cut.Price.Proof :=
    .done ⟨200,200,0,[-12359,-6921,-5407,-6593,-5132,-3365,-3639,-3169,4733,660,2038,1381,4026,2565,2025,1237,-482,40,0,-26,0,0,0,0,127,-58,15],[]⟩

theorem blocked8493_00000011 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,0,1,1⟩) : False :=
  impossible h (ws:=extras8493_00000011) (cert:=cert8493_00000011) (by decide +kernel)

private def extras8493_00000100 : List Extra :=
  [.one true (-4)]

private def cert8493_00000100 : Cut.Price.Proof :=
    .done ⟨200,193,0,[-13019,-5715,-3626,-5984,-4670,-3069,-3286,-2932,4748,-946,4027,742,4805,952,-328,2566,-1232,317,0,-48,0,0,-274,0,-22,17,-2],[(1,7)]⟩

theorem blocked8493_00000100 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,0⟩ ⟨0,1,0,0⟩) : False :=
  impossible h (ws:=extras8493_00000100) (cert:=cert8493_00000100) (by decide +kernel)

private def extras8493_00010001 : List Extra :=
  [.tangent false (16),.tangent true (16)]

private def cert8493_00010001 : Cut.Price.Proof :=
    .done ⟨1490,1390,0,[-84380,-45660,-30700,-44098,-35280,-22930,-24060,-22232,29680,10870,5572,14328,29680,10870,5572,14328,-1100,0,0,0,-1100,0,0,0,-324,189,-27],[(1,50),(2,50)]⟩

theorem blocked8493_00010001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras8493_00010001) (cert:=cert8493_00010001) (by decide +kernel)

private def extras8493_00010002 : List Extra :=
  [.tangent false (15)]

private def cert8493_00010002 : Cut.Price.Proof :=
    .done ⟨200,192,0,[-11734,-5825,-4179,-6122,-4660,-3141,-3354,-3059,4391,1165,792,2076,3892,964,2463,1140,-187,0,0,0,-141,0,0,0,-20,26,-1],[(1,8)]⟩

theorem blocked8493_00010002 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,1⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras8493_00010002) (cert:=cert8493_00010002) (by decide +kernel)

private def extras8493_00010010 : List Extra :=
  [.tangent false (18),.two true (3),.two true (4)]

private def cert8493_00010010 : Cut.Price.Proof :=
    .done ⟨200,158,0,[-12397,-5170,-2628,-5634,-4508,-2969,-3203,-2532,4760,231,1339,1957,4790,-1127,3560,881,-276,0,0,0,0,189,0,0,22,-22],[(1,6),(2,6),(3,29)]⟩

theorem blocked8493_00010010 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨21,8,4,9,3⟩ ⟨0,0,0,1⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras8493_00010010) (cert:=cert8493_00010010) (by decide +kernel)

private def masks8493 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,3⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,1⟩),
   (⟨0,0,0,0⟩,⟨0,1,0,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,1⟩,⟨0,0,1,0⟩)]

theorem complete8493 : Complete 36 ⟨21,8,4,9,3⟩ := by
  apply cover _ (by decide) (L:=masks8493) (by decide +kernel)
  intro x hx
  simp only [masks8493,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @blocked8493_00000000
  · exact @blocked8493_00000001
  · exact @blocked8493_00000002
  · exact @blocked8493_00000003
  · exact @blocked8493_00000010
  · exact @blocked8493_00000011
  · exact @blocked8493_00000100
  · exact @blocked8493_00010001
  · exact @blocked8493_00010002
  · exact @blocked8493_00010010

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full21
