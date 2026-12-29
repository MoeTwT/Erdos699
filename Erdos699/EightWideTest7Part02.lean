module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 7 through 9 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair6 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,2,3,1,0,0,0,0⟩

private theorem row6_0 : band 7 pair6 0 181 = true := by decide +kernel
private theorem row6_181 : band 7 pair6 181 36 = true := by decide +kernel
private theorem row6_217 : band 7 pair6 217 19 = true := by decide +kernel
private theorem row6_236 : band 7 pair6 236 39 = true := by decide +kernel
private theorem row6_275 : suffix 7 pair6 275 = true := by decide +kernel

private theorem row6 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,2,3,1,0,0,0,0⟩ = true :=
  checked_row (stitch row6_0 (stitch row6_181 (stitch row6_217 (stitch row6_236 (row6_275)))))

private def pair7 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,3,1,0,0,0,0⟩

private theorem row7_0 : band 7 pair7 0 215 = true := by decide +kernel
private theorem row7_215 : band 7 pair7 215 22 = true := by decide +kernel
private theorem row7_237 : band 7 pair7 237 25 = true := by decide +kernel
private theorem row7_262 : suffix 7 pair7 262 = true := by decide +kernel

private theorem row7 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,3,3,1,0,0,0,0⟩ = true :=
  checked_row (stitch row7_0 (stitch row7_215 (stitch row7_237 (row7_262))))

private def pair8 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,4,1,0,0,0,0⟩

private theorem row8_0 : band 7 pair8 0 224 = true := by decide +kernel
private theorem row8_224 : band 7 pair8 224 16 = true := by decide +kernel
private theorem row8_240 : suffix 7 pair8 240 = true := by decide +kernel

private theorem row8 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,1,4,1,0,0,0,0⟩ = true :=
  checked_row (stitch row8_0 (stitch row8_224 (row8_240)))

theorem batch7_02 :
    [⟨1,2,3,1,0,0,0,0⟩, ⟨0,3,3,1,0,0,0,0⟩, ⟨1,1,4,1,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row6, row7, row8, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
