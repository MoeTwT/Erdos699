module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 67 through 69 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair66 := pair sixth8 seventh8 8 ⟨1,2,0,5,0,0,0,0⟩

private theorem row66_0 : suffix 8 pair66 0 = true := by decide +kernel

private theorem row66 : firstRow sixth8 seventh8 8 ⟨1,2,0,5,0,0,0,0⟩ = true :=
  join (row66_0)

private def pair67 := pair sixth8 seventh8 8 ⟨0,3,0,5,0,0,0,0⟩

private theorem row67_0 : suffix 8 pair67 0 = true := by decide +kernel

private theorem row67 : firstRow sixth8 seventh8 8 ⟨0,3,0,5,0,0,0,0⟩ = true :=
  join (row67_0)

private def pair68 := pair sixth8 seventh8 8 ⟨2,0,1,5,0,0,0,0⟩

private theorem row68_0 : suffix 8 pair68 0 = true := by decide +kernel

private theorem row68 : firstRow sixth8 seventh8 8 ⟨2,0,1,5,0,0,0,0⟩ = true :=
  join (row68_0)

theorem batch8_22 :
    [⟨1,2,0,5,0,0,0,0⟩, ⟨0,3,0,5,0,0,0,0⟩, ⟨2,0,1,5,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row66, row67, row68, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
