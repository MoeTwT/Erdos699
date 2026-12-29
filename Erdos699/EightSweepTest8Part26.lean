module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 79 through 81 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair78 := pair sixth8 seventh8 8 ⟨0,1,1,6,0,0,0,0⟩

private theorem row78_0 : suffix 8 pair78 0 = true := by decide +kernel

private theorem row78 : firstRow sixth8 seventh8 8 ⟨0,1,1,6,0,0,0,0⟩ = true :=
  join (row78_0)

private def pair79 := pair sixth8 seventh8 8 ⟨0,0,2,6,0,0,0,0⟩

private theorem row79_0 : suffix 8 pair79 0 = true := by decide +kernel

private theorem row79 : firstRow sixth8 seventh8 8 ⟨0,0,2,6,0,0,0,0⟩ = true :=
  join (row79_0)

private def pair80 := pair sixth8 seventh8 8 ⟨1,0,0,7,0,0,0,0⟩

private theorem row80_0 : suffix 8 pair80 0 = true := by decide +kernel

private theorem row80 : firstRow sixth8 seventh8 8 ⟨1,0,0,7,0,0,0,0⟩ = true :=
  join (row80_0)

theorem batch8_26 :
    [⟨0,1,1,6,0,0,0,0⟩, ⟨0,0,2,6,0,0,0,0⟩, ⟨1,0,0,7,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row78, row79, row80, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
