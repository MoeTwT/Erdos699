module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 58 through 60 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair57 := pair sixth8 seventh8 8 ⟨0,3,1,4,0,0,0,0⟩

private theorem row57_0 : band 8 pair57 0 269 = true := by decide +kernel
private theorem row57_269 : band 8 pair57 269 71 = true := by decide +kernel
private theorem row57_340 : suffix 8 pair57 340 = true := by decide +kernel

private theorem row57 : firstRow sixth8 seventh8 8 ⟨0,3,1,4,0,0,0,0⟩ = true :=
  join (stitch row57_0 (stitch row57_269 (row57_340)))

private def pair58 := pair sixth8 seventh8 8 ⟨2,0,2,4,0,0,0,0⟩

private theorem row58_0 : band 8 pair58 0 242 = true := by decide +kernel
private theorem row58_242 : band 8 pair58 242 12 = true := by decide +kernel
private theorem row58_254 : band 8 pair58 254 6 = true := by decide +kernel
private theorem row58_260 : band 8 pair58 260 63 = true := by decide +kernel
private theorem row58_323 : band 8 pair58 323 5 = true := by decide +kernel
private theorem row58_328 : band 8 pair58 328 134 = true := by decide +kernel
private theorem row58_462 : suffix 8 pair58 462 = true := by decide +kernel

private theorem row58 : firstRow sixth8 seventh8 8 ⟨2,0,2,4,0,0,0,0⟩ = true :=
  join (stitch row58_0 (stitch row58_242 (stitch row58_254 (stitch row58_260 (stitch row58_323 (stitch row58_328 (row58_462)))))))

private def pair59 := pair sixth8 seventh8 8 ⟨1,1,2,4,0,0,0,0⟩

private theorem row59_0 : band 8 pair59 0 256 = true := by decide +kernel
private theorem row59_256 : band 8 pair59 256 12 = true := by decide +kernel
private theorem row59_268 : band 8 pair59 268 68 = true := by decide +kernel
private theorem row59_336 : band 8 pair59 336 11 = true := by decide +kernel
private theorem row59_347 : suffix 8 pair59 347 = true := by decide +kernel

private theorem row59 : firstRow sixth8 seventh8 8 ⟨1,1,2,4,0,0,0,0⟩ = true :=
  join (stitch row59_0 (stitch row59_256 (stitch row59_268 (stitch row59_336 (row59_347)))))

theorem batch8_19 :
    [⟨0,3,1,4,0,0,0,0⟩, ⟨2,0,2,4,0,0,0,0⟩, ⟨1,1,2,4,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row57, row58, row59, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
