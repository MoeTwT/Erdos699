module

public import Erdos699.EightGenusRules
public import Erdos699.EightGenusLosses

/-!
# Rounding certificates for axis deficits
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Full20
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

private def extras6747_00000000 : List Extra :=
  [.hit false 7 1,.hit true 7 1]

private def cert6747_00000000 : Cut.Price.Proof :=
    .cut [19,0,0,0,1,-2,1,1,-2,-2,1,1,0,0,0,1,0,0,0,0,0,0,-1,1,0,0,0,1,-1,-1,2,-1,-1,-1,-1,2,-1] ⟨12594,32,0,[54324,11888,224,15008,-1040,5560,10906,2840,-27290,10256,30376,-30150,-27290,10256,30376,-30150,-13781,7881,0,-473,-13781,7881,0,-473,-7500,4375,-625],[]⟩ (
    .done ⟨222690,270,0,[-1000552,-258470,-47940,-303050,-15408,-119287,-215230,-64145,499196,-156178,-513372,532064,499196,-156178,-513372,532064,239473,-136881,0,8212,239473,-136881,0,8212,132780,-77455,11065],[(0,217400),(2,2510),(3,2510)]⟩)

theorem blocked6747_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,6,7,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras6747_00000000) (cert:=cert6747_00000000) (by decide +kernel)

private def extras6747_00000001 : List Extra :=
  [.hit false 7 1,.tangent true (6),.tangent true (7),.tangent true (11),.hit true 6 0,.hit true 7 1]

private def cert6747_00000001 : Cut.Price.Proof :=
    .cut [-9,0,0,0,1,-1,0,-1,1,-1,2,2,2,-1,-1,-1,-1,0,0,0,0,0,-3,-1,1,1,1,1,-1,1,-1,2,-2,0,0,2,2] ⟨20000,143,0,[70813,9735,17622,39473,-41676,17462,60137,-16530,-36105,54478,-30004,-5999,-35853,19476,-34415,-16827,29624,-7104,0,1564,3742,0,0,0,-43212,20868,-3223],[(0,344),(4,2)]⟩ (
    .done ⟨20000,149,0,[-88893,-27643,-31978,-52616,28103,-24590,-66343,9909,43994,-45151,32952,9332,43710,-10895,36947,19904,-28049,6637,0,-1490,-3515,0,0,0,41990,-20350,3139],[(0,19016),(2,268),(3,4),(4,5),(6,301),(7,258)]⟩)

theorem blocked6747_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,6,7,4,7⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras6747_00000001) (cert:=cert6747_00000001) (by decide +kernel)

private def masks6747 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩)]

theorem complete6747 : Complete 36 ⟨20,6,7,4,7⟩ := by
  apply cover _ (by decide) (L:=masks6747) (by decide +kernel)
  intro x hx
  simp only [masks6747,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact @blocked6747_00000000
  · exact @blocked6747_00000001

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full20
