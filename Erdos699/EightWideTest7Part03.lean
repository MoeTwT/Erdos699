module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 10 through 12 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair9 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,4,1,0,0,0,0⟩

private theorem row9_0 : band 7 pair9 0 230 = true := by decide +kernel
private theorem row9_230 : band 7 pair9 230 32 = true := by decide +kernel
private theorem row9_262 : suffix 7 pair9 262 = true := by decide +kernel

private theorem row9 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,2,4,1,0,0,0,0⟩ = true :=
  checked_row (stitch row9_0 (stitch row9_230 (row9_262)))

private def pair10 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,5,1,0,0,0,0⟩

private theorem row10_0 : band 7 pair10 0 260 = true := by decide +kernel
private theorem row10_260 : suffix 7 pair10 260 = true := by decide +kernel

private theorem row10 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,0,5,1,0,0,0,0⟩ = true :=
  checked_row (stitch row10_0 (row10_260))

private def pair11 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,5,1,0,0,0,0⟩

private theorem row11_0 : suffix 7 pair11 0 = true := by decide +kernel

private theorem row11 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,1,5,1,0,0,0,0⟩ = true :=
  checked_row (row11_0)

theorem batch7_03 :
    [⟨0,2,4,1,0,0,0,0⟩, ⟨1,0,5,1,0,0,0,0⟩, ⟨0,1,5,1,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row9, row10, row11, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
