module

public import Erdos699.EightDoubleTable8
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 8, oriented free sections 73 through 75 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair72 := pair sixth8 seventh8 8 ⟨0,1,2,5,0,0,0,0⟩

private theorem row72_0 : suffix 8 pair72 0 = true := by decide +kernel

private theorem row72 : firstRow sixth8 seventh8 8 ⟨0,1,2,5,0,0,0,0⟩ = true :=
  join (row72_0)

private def pair73 := pair sixth8 seventh8 8 ⟨0,0,3,5,0,0,0,0⟩

private theorem row73_0 : suffix 8 pair73 0 = true := by decide +kernel

private theorem row73 : firstRow sixth8 seventh8 8 ⟨0,0,3,5,0,0,0,0⟩ = true :=
  join (row73_0)

private def pair74 := pair sixth8 seventh8 8 ⟨2,0,0,6,0,0,0,0⟩

private theorem row74_0 : suffix 8 pair74 0 = true := by decide +kernel

private theorem row74 : firstRow sixth8 seventh8 8 ⟨2,0,0,6,0,0,0,0⟩ = true :=
  join (row74_0)

theorem batch8_24 :
    [⟨0,1,2,5,0,0,0,0⟩, ⟨0,0,3,5,0,0,0,0⟩, ⟨2,0,0,6,0,0,0,0⟩].all
      (firstRow sixth8 seventh8 8) = true := by
  simp only [List.all_cons, List.all_nil, row72, row73, row74, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
