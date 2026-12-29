module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 61 through 63 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair60 := pair sixth8 seventh8 8 ⟨0,2,2,4,0,0,0,0⟩

private theorem row60_0 : band 8 pair60 0 268 = true := by decide +kernel
private theorem row60_268 : band 8 pair60 268 73 = true := by decide +kernel
private theorem row60_341 : suffix 8 pair60 341 = true := by decide +kernel

private theorem row60 : firstRow sixth8 seventh8 8 ⟨0,2,2,4,0,0,0,0⟩ = true :=
  join (stitch row60_0 (stitch row60_268 (row60_341)))

private def pair61 := pair sixth8 seventh8 8 ⟨1,0,3,4,0,0,0,0⟩

private theorem row61_0 : band 8 pair61 0 326 = true := by decide +kernel
private theorem row61_326 : band 8 pair61 326 32 = true := by decide +kernel
private theorem row61_358 : suffix 8 pair61 358 = true := by decide +kernel

private theorem row61 : firstRow sixth8 seventh8 8 ⟨1,0,3,4,0,0,0,0⟩ = true :=
  join (stitch row61_0 (stitch row61_326 (row61_358)))

private def pair62 := pair sixth8 seventh8 8 ⟨0,1,3,4,0,0,0,0⟩

private theorem row62_0 : band 8 pair62 0 341 = true := by decide +kernel
private theorem row62_341 : suffix 8 pair62 341 = true := by decide +kernel

private theorem row62 : firstRow sixth8 seventh8 8 ⟨0,1,3,4,0,0,0,0⟩ = true :=
  join (stitch row62_0 (row62_341))

theorem batch8_20 :
    [⟨0,2,2,4,0,0,0,0⟩, ⟨1,0,3,4,0,0,0,0⟩, ⟨0,1,3,4,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row60, row61, row62, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
