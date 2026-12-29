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

private def extras7484_00000000 : List Extra :=
  []

private def cert7484_00000000 : Cut.Price.Proof :=
    .done ⟨7575,7575,0,[-752816,-52440,120270,-232680,-185064,-122016,-124600,-113340,315808,-383514,455924,-57988,315808,-383514,455924,-57988,-164661,48727,0,-5469,-164661,48727,0,-5469,-7320,4270,-610],[]⟩

theorem blocked7484_00000000 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,7,4,8,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩) : False :=
  impossible h (ws:=extras7484_00000000) (cert:=cert7484_00000000) (by decide +kernel)

private def extras7484_00000001 : List Extra :=
  [.tangent true (15)]

private def cert7484_00000001 : Cut.Price.Proof :=
    .done ⟨200,193,0,[-11210,-5804,-4661,-5751,-4579,-2872,-3142,-2683,4123,537,1595,1479,3996,1524,708,1926,-363,1,0,-22,-151,0,0,0,23,-19,3],[(1,7)]⟩

theorem blocked7484_00000001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,7,4,8,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras7484_00000001) (cert:=cert7484_00000001) (by decide +kernel)

private def extras7484_00000002 : List Extra :=
  []

private def cert7484_00000002 : Cut.Price.Proof :=
    .done ⟨200,200,0,[-11350,-5547,-4577,-5718,-4747,-2928,-3214,-2712,4333,380,1408,1500,3817,1277,2331,1139,-329,-27,0,-22,-125,0,0,0,-79,28,-9],[]⟩

theorem blocked7484_00000002 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,7,4,8,4⟩ ⟨0,0,0,0⟩ ⟨0,0,0,2⟩) : False :=
  impossible h (ws:=extras7484_00000002) (cert:=cert7484_00000002) (by decide +kernel)

private def extras7484_00000010 : List Extra :=
  [.two true (4)]

private def cert7484_00000010 : Cut.Price.Proof :=
    .done ⟨200,159,0,[-12703,-4247,-2170,-5317,-4281,-2866,-2959,-2633,5160,-2547,4597,585,5007,-1907,4015,955,-1533,381,0,-59,0,242,0,0,-24,16,-1],[(1,41)]⟩

theorem blocked7484_00000010 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,7,4,8,4⟩ ⟨0,0,0,0⟩ ⟨0,0,1,0⟩) : False :=
  impossible h (ws:=extras7484_00000010) (cert:=cert7484_00000010) (by decide +kernel)

private def extras7484_00010001 : List Extra :=
  [.tangent false (15),.tangent true (15)]

private def cert7484_00010001 : Cut.Price.Proof :=
    .done ⟨8440,7946,0,[-472428,-284664,-225940,-261192,-198364,-141676,-151476,-127678,172646,82702,45398,77926,172646,82702,45398,77926,-4695,0,0,0,-4695,0,0,0,4104,-2394,342],[(1,247),(2,247)]⟩

theorem blocked7484_00010001 {μ : GridPt → ℕ} (h : Conditions 36 μ ⟨20,7,4,8,4⟩ ⟨0,0,0,1⟩ ⟨0,0,0,1⟩) : False :=
  impossible h (ws:=extras7484_00010001) (cert:=cert7484_00010001) (by decide +kernel)

private def masks7484 : List (Loss × Loss) :=
  [(⟨0,0,0,0⟩,⟨0,0,0,0⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,1⟩),
   (⟨0,0,0,0⟩,⟨0,0,0,2⟩),
   (⟨0,0,0,0⟩,⟨0,0,1,0⟩),
   (⟨0,0,0,1⟩,⟨0,0,0,1⟩)]

theorem complete7484 : Complete 36 ⟨20,7,4,8,4⟩ := by
  apply cover _ (by decide) (L:=masks7484) (by decide +kernel)
  intro x hx
  simp only [masks7484,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact @blocked7484_00000000
  · exact @blocked7484_00000001
  · exact @blocked7484_00000002
  · exact @blocked7484_00000010
  · exact @blocked7484_00010001

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Full20
