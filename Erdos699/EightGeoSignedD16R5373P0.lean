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

private def extras5373_00000000 : List Extra :=
  []

private def tests5373_00000000 : List EndTest :=
  []

private def cert5373_00000000 : Cut.Price.Proof :=
    .done ⟨1012,0,0,[-1680,1386,2130,198,144,280,216,147,840,-2895,2604,-939,840,-2895,2604,-939,-1092,353,0,-35,-1092,353,0,-35,-36,21,-3],[]⟩

theorem blocked5373_00000000 {μ : GridPt → ℕ} (h : Conditions μ ⟨16,5,3,7,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras5373_00000000) (ts:=tests5373_00000000) (cert:=cert5373_00000000) (by decide +kernel)

private def extras5373_00000001 : List Extra :=
  [.tangent true (16)]

private def tests5373_00000001 : List EndTest :=
  []

private def cert5373_00000001 : Cut.Price.Proof :=
    .done ⟨200,194,0,[-10723,-4389,-2616,-4923,-3806,-2442,-2701,-2251,4119,-1143,2892,814,3883,500,1133,1748,-853,173,0,-34,-206,0,0,0,51,-30,6],[(1,6)]⟩

theorem blocked5373_00000001 {μ : GridPt → ℕ} (h : Conditions μ ⟨16,5,3,7,3⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras5373_00000001) (ts:=tests5373_00000001) (cert:=cert5373_00000001) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
