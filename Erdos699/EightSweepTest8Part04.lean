module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 13 through 15 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair12 := pair sixth8 seventh8 8 ⟨0,2,5,1,0,0,0,0⟩

private theorem row12_0 : band 8 pair12 0 322 = true := by decide +kernel
private theorem row12_322 : band 8 pair12 322 12 = true := by decide +kernel
private theorem row12_334 : band 8 pair12 334 5 = true := by decide +kernel
private theorem row12_339 : band 8 pair12 339 34 = true := by decide +kernel
private theorem row12_373 : band 8 pair12 373 4 = true := by decide +kernel
private theorem row12_377 : band 8 pair12 377 11 = true := by decide +kernel
private theorem row12_388 : band 8 pair12 388 2 = true := by decide +kernel
private theorem row12_390 : band 8 pair12 390 5 = true := by decide +kernel
private theorem row12_395 : suffix 8 pair12 395 = true := by decide +kernel

private theorem row12 : firstRow sixth8 seventh8 8 ⟨0,2,5,1,0,0,0,0⟩ = true :=
  join (stitch row12_0 (stitch row12_322 (stitch row12_334 (stitch row12_339 (stitch row12_373 (stitch row12_377 (stitch row12_388 (stitch row12_390 (row12_395)))))))))

private def pair13 := pair sixth8 seventh8 8 ⟨1,0,6,1,0,0,0,0⟩

private theorem row13_0 : band 8 pair13 0 370 = true := by decide +kernel
private theorem row13_370 : band 8 pair13 370 8 = true := by decide +kernel
private theorem row13_378 : band 8 pair13 378 23 = true := by decide +kernel
private theorem row13_401 : suffix 8 pair13 401 = true := by decide +kernel

private theorem row13 : firstRow sixth8 seventh8 8 ⟨1,0,6,1,0,0,0,0⟩ = true :=
  join (stitch row13_0 (stitch row13_370 (stitch row13_378 (row13_401))))

private def pair14 := pair sixth8 seventh8 8 ⟨0,1,6,1,0,0,0,0⟩

private theorem row14_0 : band 8 pair14 0 378 = true := by decide +kernel
private theorem row14_378 : band 8 pair14 378 45 = true := by decide +kernel
private theorem row14_423 : suffix 8 pair14 423 = true := by decide +kernel

private theorem row14 : firstRow sixth8 seventh8 8 ⟨0,1,6,1,0,0,0,0⟩ = true :=
  join (stitch row14_0 (stitch row14_378 (row14_423)))

theorem batch8_04 :
    [⟨0,2,5,1,0,0,0,0⟩, ⟨1,0,6,1,0,0,0,0⟩, ⟨0,1,6,1,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row12, row13, row14, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
