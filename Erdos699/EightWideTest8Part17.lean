module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 52 through 54 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair51 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,2,0,4,0,0,0,0⟩

private theorem row51_0 : band 8 pair51 0 242 = true := by decide +kernel
private theorem row51_242 : band 8 pair51 242 81 = true := by decide +kernel
private theorem row51_323 : suffix 8 pair51 323 = true := by decide +kernel

private theorem row51 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,2,0,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row51_0 (stitch row51_242 (row51_323)))

private def pair52 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,3,0,4,0,0,0,0⟩

private theorem row52_0 : band 8 pair52 0 346 = true := by decide +kernel
private theorem row52_346 : suffix 8 pair52 346 = true := by decide +kernel

private theorem row52 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,3,0,4,0,0,0,0⟩ = true :=
  checked_eight (stitch row52_0 (row52_346))

private def pair53 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,4,0,4,0,0,0,0⟩

private theorem row53_0 : suffix 8 pair53 0 = true := by decide +kernel

private theorem row53 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,4,0,4,0,0,0,0⟩ = true :=
  checked_eight (row53_0)

theorem batch8_17 :
    [⟨2,2,0,4,0,0,0,0⟩, ⟨1,3,0,4,0,0,0,0⟩, ⟨0,4,0,4,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row51, row52, row53, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
