module

public import Erdos699.EightGeoSignedMatrix16

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras5545_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def tests5545_00000000 : List EndTest :=
  []

private def cert5545_00000000 : Cut.Price.Proof :=
    .cut [18,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨57684,150,0,[250216,56184,2444,70240,-3744,26248,50690,13698,-125708,46102,139168,-138606,-125708,46102,139168,-138606,-63361,36189,0,-2175,-63361,36189,0,-2175,-34344,20034,-2862],[]⟩ (
    .done ⟨2000,4,0,[-9024,-2282,-381,-2705,-112,-1063,-1915,-584,4495,-1453,-4668,4810,4495,-1453,-4668,4810,2164,-1239,0,74,2164,-1239,0,74,1188,-693,99],[(0,1969),(2,14),(3,14)]⟩)

theorem blocked5545_00000000 {μ : GridPt → ℕ} (h : Conditions μ ⟨16,5,5,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5545_00000000) (ts:=tests5545_00000000) (cert:=cert5545_00000000) (by decide +kernel)

private def extras5545_00000001 : List Extra :=
  [.hit false 6 0,.hit false 7 1,.tangent true (5),.tangent true (11),.hit true 6 1,.hit true 6 0,.hit true 7 1]

private def tests5545_00000001 : List EndTest :=
  []

private def cert5545_00000001 : Cut.Price.Proof :=
    .cut [-5,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨20000,114,0,[73815,12622,20105,42028,-39925,18701,62140,-15662,-37481,53510,-30685,-6564,-37247,18235,-35410,-17237,29602,-7081,0,1565,3701,0,0,0,-43637,21101,-3259],[(0,727),(1,321),(4,4),(5,201)]⟩ (
    .done ⟨2000,12,0,[-8289,-2400,-2863,-4847,2859,-2241,-6236,1043,4106,-4448,3108,837,4085,-1141,3492,1867,-2698,638,0,-143,-337,0,0,0,4013,-1943,300],[(0,1826),(1,37),(3,31),(4,1),(7,39),(8,54)]⟩)

theorem blocked5545_00000001 {μ : GridPt → ℕ} (h : Conditions μ ⟨16,5,5,4,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5545_00000001) (ts:=tests5545_00000001) (cert:=cert5545_00000001) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
