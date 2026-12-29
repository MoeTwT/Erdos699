module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 46 through 48 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair45 := pair sixth8 seventh8 8 ⟨0,2,3,3,0,0,0,0⟩

private theorem row45_0 : band 8 pair45 0 256 = true := by decide +kernel
private theorem row45_256 : band 8 pair45 256 10 = true := by decide +kernel
private theorem row45_266 : band 8 pair45 266 59 = true := by decide +kernel
private theorem row45_325 : band 8 pair45 325 12 = true := by decide +kernel
private theorem row45_337 : band 8 pair45 337 3 = true := by decide +kernel
private theorem row45_340 : band 8 pair45 340 7 = true := by decide +kernel
private theorem row45_347 : band 8 pair45 347 32 = true := by decide +kernel
private theorem row45_379 : band 8 pair45 379 14 = true := by decide +kernel
private theorem row45_393 : suffix 8 pair45 393 = true := by decide +kernel

private theorem row45 : firstRow sixth8 seventh8 8 ⟨0,2,3,3,0,0,0,0⟩ = true :=
  join (stitch row45_0 (stitch row45_256 (stitch row45_266 (stitch row45_325 (stitch row45_337 (stitch row45_340 (stitch row45_347 (stitch row45_379 (row45_393)))))))))

private def pair46 := pair sixth8 seventh8 8 ⟨1,0,4,3,0,0,0,0⟩

private theorem row46_0 : band 8 pair46 0 258 = true := by decide +kernel
private theorem row46_258 : band 8 pair46 258 68 = true := by decide +kernel
private theorem row46_326 : band 8 pair46 326 12 = true := by decide +kernel
private theorem row46_338 : band 8 pair46 338 7 = true := by decide +kernel
private theorem row46_345 : band 8 pair46 345 36 = true := by decide +kernel
private theorem row46_381 : band 8 pair46 381 25 = true := by decide +kernel
private theorem row46_406 : suffix 8 pair46 406 = true := by decide +kernel

private theorem row46 : firstRow sixth8 seventh8 8 ⟨1,0,4,3,0,0,0,0⟩ = true :=
  join (stitch row46_0 (stitch row46_258 (stitch row46_326 (stitch row46_338 (stitch row46_345 (stitch row46_381 (row46_406)))))))

private def pair47 := pair sixth8 seventh8 8 ⟨0,1,4,3,0,0,0,0⟩

private theorem row47_0 : band 8 pair47 0 334 = true := by decide +kernel
private theorem row47_334 : band 8 pair47 334 18 = true := by decide +kernel
private theorem row47_352 : band 8 pair47 352 42 = true := by decide +kernel
private theorem row47_394 : suffix 8 pair47 394 = true := by decide +kernel

private theorem row47 : firstRow sixth8 seventh8 8 ⟨0,1,4,3,0,0,0,0⟩ = true :=
  join (stitch row47_0 (stitch row47_334 (stitch row47_352 (row47_394))))

theorem batch8_15 :
    [⟨0,2,3,3,0,0,0,0⟩, ⟨1,0,4,3,0,0,0,0⟩, ⟨0,1,4,3,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row45, row46, row47, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
