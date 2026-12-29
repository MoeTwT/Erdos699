module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 49 through 51 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair48 := pair sixth7 seventh7 7 ⟨0,0,3,4,0,0,0,0⟩

private theorem row48_0 : suffix 7 pair48 0 = true := by decide +kernel

private theorem row48 : firstRow sixth7 seventh7 7 ⟨0,0,3,4,0,0,0,0⟩ = true :=
  join (row48_0)

private def pair49 := pair sixth7 seventh7 7 ⟨2,0,0,5,0,0,0,0⟩

private theorem row49_0 : suffix 7 pair49 0 = true := by decide +kernel

private theorem row49 : firstRow sixth7 seventh7 7 ⟨2,0,0,5,0,0,0,0⟩ = true :=
  join (row49_0)

private def pair50 := pair sixth7 seventh7 7 ⟨1,1,0,5,0,0,0,0⟩

private theorem row50_0 : suffix 7 pair50 0 = true := by decide +kernel

private theorem row50 : firstRow sixth7 seventh7 7 ⟨1,1,0,5,0,0,0,0⟩ = true :=
  join (row50_0)

theorem batch7_16 :
    [⟨0,0,3,4,0,0,0,0⟩, ⟨2,0,0,5,0,0,0,0⟩, ⟨1,1,0,5,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row48, row49, row50, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
