module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 1 through 3 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair0 := pair sixth8 seventh8 8 ⟨0,4,4,0,0,0,0,0⟩

private theorem row0_0 : band 8 pair0 0 238 = true := by decide +kernel
private theorem row0_238 : band 8 pair0 238 21 = true := by decide +kernel
private theorem row0_259 : band 8 pair0 259 58 = true := by decide +kernel
private theorem row0_317 : band 8 pair0 317 4 = true := by decide +kernel
private theorem row0_321 : band 8 pair0 321 3 = true := by decide +kernel
private theorem row0_324 : band 8 pair0 324 8 = true := by decide +kernel
private theorem row0_332 : band 8 pair0 332 1 = true := by decide +kernel
private theorem row0_333 : band 8 pair0 333 3 = true := by decide +kernel
private theorem row0_336 : band 8 pair0 336 36 = true := by decide +kernel
private theorem row0_372 : band 8 pair0 372 2 = true := by decide +kernel
private theorem row0_374 : band 8 pair0 374 3 = true := by decide +kernel
private theorem row0_377 : band 8 pair0 377 10 = true := by decide +kernel
private theorem row0_387 : band 8 pair0 387 1 = true := by decide +kernel
private theorem row0_388 : suffix 8 pair0 388 = true := by decide +kernel

private theorem row0 : firstRow sixth8 seventh8 8 ⟨0,4,4,0,0,0,0,0⟩ = true :=
  join (stitch row0_0 (stitch row0_238 (stitch row0_259 (stitch row0_317 (stitch row0_321 (stitch row0_324 (stitch row0_332 (stitch row0_333 (stitch row0_336 (stitch row0_372 (stitch row0_374 (stitch row0_377 (stitch row0_387 (row0_388))))))))))))))

private def pair1 := pair sixth8 seventh8 8 ⟨0,3,5,0,0,0,0,0⟩

private theorem row1_0 : band 8 pair1 0 313 = true := by decide +kernel
private theorem row1_313 : band 8 pair1 313 19 = true := by decide +kernel
private theorem row1_332 : band 8 pair1 332 4 = true := by decide +kernel
private theorem row1_336 : band 8 pair1 336 36 = true := by decide +kernel
private theorem row1_372 : band 8 pair1 372 2 = true := by decide +kernel
private theorem row1_374 : band 8 pair1 374 3 = true := by decide +kernel
private theorem row1_377 : band 8 pair1 377 11 = true := by decide +kernel
private theorem row1_388 : band 8 pair1 388 3 = true := by decide +kernel
private theorem row1_391 : band 8 pair1 391 98 = true := by decide +kernel
private theorem row1_489 : suffix 8 pair1 489 = true := by decide +kernel

private theorem row1 : firstRow sixth8 seventh8 8 ⟨0,3,5,0,0,0,0,0⟩ = true :=
  join (stitch row1_0 (stitch row1_313 (stitch row1_332 (stitch row1_336 (stitch row1_372 (stitch row1_374 (stitch row1_377 (stitch row1_388 (stitch row1_391 (row1_489))))))))))

private def pair2 := pair sixth8 seventh8 8 ⟨0,2,6,0,0,0,0,0⟩

private theorem row2_0 : band 8 pair2 0 370 = true := by decide +kernel
private theorem row2_370 : band 8 pair2 370 18 = true := by decide +kernel
private theorem row2_388 : band 8 pair2 388 33 = true := by decide +kernel
private theorem row2_421 : suffix 8 pair2 421 = true := by decide +kernel

private theorem row2 : firstRow sixth8 seventh8 8 ⟨0,2,6,0,0,0,0,0⟩ = true :=
  join (stitch row2_0 (stitch row2_370 (stitch row2_388 (row2_421))))

theorem batch8_00 :
    [⟨0,4,4,0,0,0,0,0⟩, ⟨0,3,5,0,0,0,0,0⟩, ⟨0,2,6,0,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row0, row1, row2, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
