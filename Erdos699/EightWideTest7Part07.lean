module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 22 through 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair21 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,3,2,0,0,0,0⟩

private theorem row21_0 : band 7 pair21 0 184 = true := by decide +kernel
private theorem row21_184 : band 7 pair21 184 45 = true := by decide +kernel
private theorem row21_229 : band 7 pair21 229 34 = true := by decide +kernel
private theorem row21_263 : suffix 7 pair21 263 = true := by decide +kernel

private theorem row21 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,3,2,0,0,0,0⟩ = true :=
  checked_row (stitch row21_0 (stitch row21_184 (stitch row21_229 (row21_263))))

private def pair22 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,3,2,0,0,0,0⟩

private theorem row22_0 : band 7 pair22 0 230 = true := by decide +kernel
private theorem row22_230 : band 7 pair22 230 34 = true := by decide +kernel
private theorem row22_264 : suffix 7 pair22 264 = true := by decide +kernel

private theorem row22 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,3,2,0,0,0,0⟩ = true :=
  checked_row (stitch row22_0 (stitch row22_230 (row22_264)))

private def pair23 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,4,2,0,0,0,0⟩

private theorem row23_0 : band 7 pair23 0 232 = true := by decide +kernel
private theorem row23_232 : suffix 7 pair23 232 = true := by decide +kernel

private theorem row23 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,4,2,0,0,0,0⟩ = true :=
  checked_row (stitch row23_0 (row23_232))

theorem batch7_07 :
    [⟨1,1,3,2,0,0,0,0⟩, ⟨0,2,3,2,0,0,0,0⟩, ⟨1,0,4,2,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row21, row22, row23, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
