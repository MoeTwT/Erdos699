module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 40 through 42 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair39 := pair sixth7 seventh7 7 ⟨3,0,0,4,0,0,0,0⟩

private theorem row39_0 : suffix 7 pair39 0 = true := by decide +kernel

private theorem row39 : firstRow sixth7 seventh7 7 ⟨3,0,0,4,0,0,0,0⟩ = true :=
  join (row39_0)

private def pair40 := pair sixth7 seventh7 7 ⟨2,1,0,4,0,0,0,0⟩

private theorem row40_0 : suffix 7 pair40 0 = true := by decide +kernel

private theorem row40 : firstRow sixth7 seventh7 7 ⟨2,1,0,4,0,0,0,0⟩ = true :=
  join (row40_0)

private def pair41 := pair sixth7 seventh7 7 ⟨1,2,0,4,0,0,0,0⟩

private theorem row41_0 : suffix 7 pair41 0 = true := by decide +kernel

private theorem row41 : firstRow sixth7 seventh7 7 ⟨1,2,0,4,0,0,0,0⟩ = true :=
  join (row41_0)

theorem batch7_13 :
    [⟨3,0,0,4,0,0,0,0⟩, ⟨2,1,0,4,0,0,0,0⟩, ⟨1,2,0,4,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row39, row40, row41, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
