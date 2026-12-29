module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 46 through 48 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair45 := pair sixth7 seventh7 7 ⟨0,2,1,4,0,0,0,0⟩

private theorem row45_0 : suffix 7 pair45 0 = true := by decide +kernel

private theorem row45 : firstRow sixth7 seventh7 7 ⟨0,2,1,4,0,0,0,0⟩ = true :=
  join (row45_0)

private def pair46 := pair sixth7 seventh7 7 ⟨1,0,2,4,0,0,0,0⟩

private theorem row46_0 : suffix 7 pair46 0 = true := by decide +kernel

private theorem row46 : firstRow sixth7 seventh7 7 ⟨1,0,2,4,0,0,0,0⟩ = true :=
  join (row46_0)

private def pair47 := pair sixth7 seventh7 7 ⟨0,1,2,4,0,0,0,0⟩

private theorem row47_0 : suffix 7 pair47 0 = true := by decide +kernel

private theorem row47 : firstRow sixth7 seventh7 7 ⟨0,1,2,4,0,0,0,0⟩ = true :=
  join (row47_0)

theorem batch7_15 :
    [⟨0,2,1,4,0,0,0,0⟩, ⟨1,0,2,4,0,0,0,0⟩, ⟨0,1,2,4,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row45, row46, row47, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
