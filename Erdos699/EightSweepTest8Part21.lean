module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 64 through 66 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair63 := pair sixth8 seventh8 8 ⟨0,0,4,4,0,0,0,0⟩

private theorem row63_0 : suffix 8 pair63 0 = true := by decide +kernel

private theorem row63 : firstRow sixth8 seventh8 8 ⟨0,0,4,4,0,0,0,0⟩ = true :=
  join (row63_0)

private def pair64 := pair sixth8 seventh8 8 ⟨3,0,0,5,0,0,0,0⟩

private theorem row64_0 : band 8 pair64 0 250 = true := by decide +kernel
private theorem row64_250 : suffix 8 pair64 250 = true := by decide +kernel

private theorem row64 : firstRow sixth8 seventh8 8 ⟨3,0,0,5,0,0,0,0⟩ = true :=
  join (stitch row64_0 (row64_250))

private def pair65 := pair sixth8 seventh8 8 ⟨2,1,0,5,0,0,0,0⟩

private theorem row65_0 : band 8 pair65 0 257 = true := by decide +kernel
private theorem row65_257 : suffix 8 pair65 257 = true := by decide +kernel

private theorem row65 : firstRow sixth8 seventh8 8 ⟨2,1,0,5,0,0,0,0⟩ = true :=
  join (stitch row65_0 (row65_257))

theorem batch8_21 :
    [⟨0,0,4,4,0,0,0,0⟩, ⟨3,0,0,5,0,0,0,0⟩, ⟨2,1,0,5,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row63, row64, row65, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
