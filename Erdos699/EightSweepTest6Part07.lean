module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 22 through 24 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair21 := pair sixth6 seventh6 6 ⟨0,1,3,2,0,0,0,0⟩

private theorem row21_0 : band 6 pair21 0 162 = true := by decide +kernel
private theorem row21_162 : suffix 6 pair21 162 = true := by decide +kernel

private theorem row21 : firstRow sixth6 seventh6 6 ⟨0,1,3,2,0,0,0,0⟩ = true :=
  join (stitch row21_0 (row21_162))

private def pair22 := pair sixth6 seventh6 6 ⟨0,0,4,2,0,0,0,0⟩

private theorem row22_0 : suffix 6 pair22 0 = true := by decide +kernel

private theorem row22 : firstRow sixth6 seventh6 6 ⟨0,0,4,2,0,0,0,0⟩ = true :=
  join (row22_0)

private def pair23 := pair sixth6 seventh6 6 ⟨3,0,0,3,0,0,0,0⟩

private theorem row23_0 : band 6 pair23 0 111 = true := by decide +kernel
private theorem row23_111 : suffix 6 pair23 111 = true := by decide +kernel

private theorem row23 : firstRow sixth6 seventh6 6 ⟨3,0,0,3,0,0,0,0⟩ = true :=
  join (stitch row23_0 (row23_111))

theorem batch6_07 :
    [⟨0,1,3,2,0,0,0,0⟩, ⟨0,0,4,2,0,0,0,0⟩, ⟨3,0,0,3,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row21, row22, row23, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
