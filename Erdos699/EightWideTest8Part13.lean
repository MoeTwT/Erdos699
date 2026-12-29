module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 40 through 42 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair39 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨3,0,2,3,0,0,0,0⟩

private theorem row39_0 : band 8 pair39 0 230 = true := by decide +kernel
private theorem row39_230 : band 8 pair39 230 68 = true := by decide +kernel
private theorem row39_298 : band 8 pair39 298 25 = true := by decide +kernel
private theorem row39_323 : suffix 8 pair39 323 = true := by decide +kernel

private theorem row39 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨3,0,2,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row39_0 (stitch row39_230 (stitch row39_298 (row39_323))))

private def pair40 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,1,2,3,0,0,0,0⟩

private theorem row40_0 : band 8 pair40 0 271 = true := by decide +kernel
private theorem row40_271 : band 8 pair40 271 72 = true := by decide +kernel
private theorem row40_343 : suffix 8 pair40 343 = true := by decide +kernel

private theorem row40 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,1,2,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row40_0 (stitch row40_271 (row40_343)))

private def pair41 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,2,2,3,0,0,0,0⟩

private theorem row41_0 : band 8 pair41 0 326 = true := by decide +kernel
private theorem row41_326 : band 8 pair41 326 53 = true := by decide +kernel
private theorem row41_379 : suffix 8 pair41 379 = true := by decide +kernel

private theorem row41 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,2,2,3,0,0,0,0⟩ = true :=
  checked_eight (stitch row41_0 (stitch row41_326 (row41_379)))

theorem batch8_13 :
    [⟨3,0,2,3,0,0,0,0⟩, ⟨2,1,2,3,0,0,0,0⟩, ⟨1,2,2,3,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row39, row40, row41, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
