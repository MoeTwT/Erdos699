module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 52 through 54 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair51 := pair sixth7 seventh7 7 ⟨0,2,0,5,0,0,0,0⟩

private theorem row51_0 : suffix 7 pair51 0 = true := by decide +kernel

private theorem row51 : firstRow sixth7 seventh7 7 ⟨0,2,0,5,0,0,0,0⟩ = true :=
  join (row51_0)

private def pair52 := pair sixth7 seventh7 7 ⟨1,0,1,5,0,0,0,0⟩

private theorem row52_0 : suffix 7 pair52 0 = true := by decide +kernel

private theorem row52 : firstRow sixth7 seventh7 7 ⟨1,0,1,5,0,0,0,0⟩ = true :=
  join (row52_0)

private def pair53 := pair sixth7 seventh7 7 ⟨0,1,1,5,0,0,0,0⟩

private theorem row53_0 : suffix 7 pair53 0 = true := by decide +kernel

private theorem row53 : firstRow sixth7 seventh7 7 ⟨0,1,1,5,0,0,0,0⟩ = true :=
  join (row53_0)

theorem batch7_17 :
    [⟨0,2,0,5,0,0,0,0⟩, ⟨1,0,1,5,0,0,0,0⟩, ⟨0,1,1,5,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row51, row52, row53, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
