module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 22 through 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair21 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,3,2,2,0,0,0,0⟩

private theorem row21_0 : band 8 pair21 0 261 = true := by decide +kernel
private theorem row21_261 : band 8 pair21 261 74 = true := by decide +kernel
private theorem row21_335 : band 8 pair21 335 53 = true := by decide +kernel
private theorem row21_388 : suffix 8 pair21 388 = true := by decide +kernel

private theorem row21 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,3,2,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row21_0 (stitch row21_261 (stitch row21_335 (row21_388))))

private def pair22 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,4,2,2,0,0,0,0⟩

private theorem row22_0 : band 8 pair22 0 265 = true := by decide +kernel
private theorem row22_265 : band 8 pair22 265 71 = true := by decide +kernel
private theorem row22_336 : band 8 pair22 336 39 = true := by decide +kernel
private theorem row22_375 : suffix 8 pair22 375 = true := by decide +kernel

private theorem row22 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,4,2,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row22_0 (stitch row22_265 (stitch row22_336 (row22_375))))

private def pair23 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,1,3,2,0,0,0,0⟩

private theorem row23_0 : band 8 pair23 0 244 = true := by decide +kernel
private theorem row23_244 : band 8 pair23 244 87 = true := by decide +kernel
private theorem row23_331 : band 8 pair23 331 58 = true := by decide +kernel
private theorem row23_389 : suffix 8 pair23 389 = true := by decide +kernel

private theorem row23 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,1,3,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row23_0 (stitch row23_244 (stitch row23_331 (row23_389))))

theorem batch8_07 :
    [⟨1,3,2,2,0,0,0,0⟩, ⟨0,4,2,2,0,0,0,0⟩, ⟨2,1,3,2,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row21, row22, row23, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
