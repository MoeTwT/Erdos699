module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 31 through 33 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair30 := pair sixth6 seventh6 6 ⟨1,0,2,3,0,0,0,0⟩

private theorem row30_0 : band 6 pair30 0 157 = true := by decide +kernel
private theorem row30_157 : suffix 6 pair30 157 = true := by decide +kernel

private theorem row30 : firstRow sixth6 seventh6 6 ⟨1,0,2,3,0,0,0,0⟩ = true :=
  join (stitch row30_0 (row30_157))

private def pair31 := pair sixth6 seventh6 6 ⟨0,1,2,3,0,0,0,0⟩

private theorem row31_0 : suffix 6 pair31 0 = true := by decide +kernel

private theorem row31 : firstRow sixth6 seventh6 6 ⟨0,1,2,3,0,0,0,0⟩ = true :=
  join (row31_0)

private def pair32 := pair sixth6 seventh6 6 ⟨0,0,3,3,0,0,0,0⟩

private theorem row32_0 : suffix 6 pair32 0 = true := by decide +kernel

private theorem row32 : firstRow sixth6 seventh6 6 ⟨0,0,3,3,0,0,0,0⟩ = true :=
  join (row32_0)

theorem batch6_10 :
    [⟨1,0,2,3,0,0,0,0⟩, ⟨0,1,2,3,0,0,0,0⟩, ⟨0,0,3,3,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row30, row31, row32, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
