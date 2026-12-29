module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 55 through 57 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair54 := pair sixth7 seventh7 7 ⟨0,0,2,5,0,0,0,0⟩

private theorem row54_0 : suffix 7 pair54 0 = true := by decide +kernel

private theorem row54 : firstRow sixth7 seventh7 7 ⟨0,0,2,5,0,0,0,0⟩ = true :=
  join (row54_0)

private def pair55 := pair sixth7 seventh7 7 ⟨1,0,0,6,0,0,0,0⟩

private theorem row55_0 : suffix 7 pair55 0 = true := by decide +kernel

private theorem row55 : firstRow sixth7 seventh7 7 ⟨1,0,0,6,0,0,0,0⟩ = true :=
  join (row55_0)

private def pair56 := pair sixth7 seventh7 7 ⟨0,1,0,6,0,0,0,0⟩

private theorem row56_0 : suffix 7 pair56 0 = true := by decide +kernel

private theorem row56 : firstRow sixth7 seventh7 7 ⟨0,1,0,6,0,0,0,0⟩ = true :=
  join (row56_0)

theorem batch7_18 :
    [⟨0,0,2,5,0,0,0,0⟩, ⟨1,0,0,6,0,0,0,0⟩, ⟨0,1,0,6,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row54, row55, row56, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
