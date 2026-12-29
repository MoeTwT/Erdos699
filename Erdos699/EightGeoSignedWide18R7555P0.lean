module

public import Erdos699.EightGenusRules

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras7555_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert7555_00000000 : Cut.Price.Proof :=
    .cut [22,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨29236,126,0,[123824,26672,-272,33916,-3160,12392,24716,6098,-62542,23762,70902,-69838,-62542,23762,70902,-69838,-32133,18319,0,-1105,-32133,18319,0,-1105,-17376,10136,-1448],[]⟩ (
    .done ⟨963310,2562,0,[-4396932,-1100778,-179844,-1316810,-58924,-517341,-928078,-294743,2185656,-721082,-2260388,2337428,2185656,-721082,-2260388,2337428,1045999,-600451,0,35752,1045999,-600451,0,35752,572580,-334005,47715],[(0,955584),(2,2582),(3,2582)]⟩)

theorem blocked7555_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨18,7,5,5,5⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7555_00000000) (cert:=cert7555_00000000) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full18
