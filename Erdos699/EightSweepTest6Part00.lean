module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 1 through 3 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair0 := pair sixth6 seventh6 6 ⟨0,3,3,0,0,0,0,0⟩

private theorem row0_0 : band 6 pair0 0 156 = true := by decide +kernel
private theorem row0_156 : suffix 6 pair0 156 = true := by decide +kernel

private theorem row0 : firstRow sixth6 seventh6 6 ⟨0,3,3,0,0,0,0,0⟩ = true :=
  join (stitch row0_0 (row0_156))

private def pair1 := pair sixth6 seventh6 6 ⟨0,2,4,0,0,0,0,0⟩

private theorem row1_0 : suffix 6 pair1 0 = true := by decide +kernel

private theorem row1 : firstRow sixth6 seventh6 6 ⟨0,2,4,0,0,0,0,0⟩ = true :=
  join (row1_0)

private def pair2 := pair sixth6 seventh6 6 ⟨0,1,5,0,0,0,0,0⟩

private theorem row2_0 : suffix 6 pair2 0 = true := by decide +kernel

private theorem row2 : firstRow sixth6 seventh6 6 ⟨0,1,5,0,0,0,0,0⟩ = true :=
  join (row2_0)

theorem batch6_00 :
    [⟨0,3,3,0,0,0,0,0⟩, ⟨0,2,4,0,0,0,0,0⟩, ⟨0,1,5,0,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row0, row1, row2, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
