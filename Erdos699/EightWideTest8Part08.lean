module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 8, oriented free sections 25 through 27 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair24 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨1,2,3,2,0,0,0,0⟩

private theorem row24_0 : band 8 pair24 0 322 = true := by decide +kernel
private theorem row24_322 : band 8 pair24 322 53 = true := by decide +kernel
private theorem row24_375 : band 8 pair24 375 13 = true := by decide +kernel
private theorem row24_388 : suffix 8 pair24 388 = true := by decide +kernel

private theorem row24 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨1,2,3,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row24_0 (stitch row24_322 (stitch row24_375 (row24_388))))

private def pair25 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨0,3,3,2,0,0,0,0⟩

private theorem row25_0 : band 8 pair25 0 323 = true := by decide +kernel
private theorem row25_323 : band 8 pair25 323 23 = true := by decide +kernel
private theorem row25_346 : band 8 pair25 346 48 = true := by decide +kernel
private theorem row25_394 : suffix 8 pair25 394 = true := by decide +kernel

private theorem row25 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨0,3,3,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row25_0 (stitch row25_323 (stitch row25_346 (row25_394))))

private def pair26 := testPair8 sixth8 seventh8 (rapidOccupied 8) ⟨2,0,4,2,0,0,0,0⟩

private theorem row26_0 : band 8 pair26 0 300 = true := by decide +kernel
private theorem row26_300 : band 8 pair26 300 37 = true := by decide +kernel
private theorem row26_337 : band 8 pair26 337 41 = true := by decide +kernel
private theorem row26_378 : suffix 8 pair26 378 = true := by decide +kernel

private theorem row26 : scanOne sixth8 seventh8 8 (rapidOccupied 8) ⟨2,0,4,2,0,0,0,0⟩ = true :=
  checked_eight (stitch row26_0 (stitch row26_300 (stitch row26_337 (row26_378))))

theorem batch8_08 :
    [⟨1,2,3,2,0,0,0,0⟩, ⟨0,3,3,2,0,0,0,0⟩, ⟨2,0,4,2,0,0,0,0⟩].all
      (scanOne sixth8 seventh8 8 (rapidOccupied 8)) = true := by
  simp only [List.all_cons, List.all_nil, row24, row25, row26, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
