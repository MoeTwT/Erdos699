module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 34 through 36 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair33 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨2,0,2,3,0,0,0,0⟩

private theorem row33_0 : band 7 pair33 0 175 = true := by decide +kernel
private theorem row33_175 : band 7 pair33 175 43 = true := by decide +kernel
private theorem row33_218 : suffix 7 pair33 218 = true := by decide +kernel

private theorem row33 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨2,0,2,3,0,0,0,0⟩ = true :=
  checked_row (stitch row33_0 (stitch row33_175 (row33_218)))

private def pair34 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,2,3,0,0,0,0⟩

private theorem row34_0 : band 7 pair34 0 218 = true := by decide +kernel
private theorem row34_218 : suffix 7 pair34 218 = true := by decide +kernel

private theorem row34 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,2,3,0,0,0,0⟩ = true :=
  checked_row (stitch row34_0 (row34_218))

private def pair35 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,2,3,0,0,0,0⟩

private theorem row35_0 : band 7 pair35 0 239 = true := by decide +kernel
private theorem row35_239 : suffix 7 pair35 239 = true := by decide +kernel

private theorem row35 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,2,3,0,0,0,0⟩ = true :=
  checked_row (stitch row35_0 (row35_239))

theorem batch7_11 :
    [⟨2,0,2,3,0,0,0,0⟩, ⟨1,1,2,3,0,0,0,0⟩, ⟨0,2,2,3,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row33, row34, row35, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
