module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 37 through 39 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair36 := pair sixth6 seventh6 6 ⟨1,0,1,4,0,0,0,0⟩

private theorem row36_0 : suffix 6 pair36 0 = true := by decide +kernel

private theorem row36 : firstRow sixth6 seventh6 6 ⟨1,0,1,4,0,0,0,0⟩ = true :=
  join (row36_0)

private def pair37 := pair sixth6 seventh6 6 ⟨0,1,1,4,0,0,0,0⟩

private theorem row37_0 : suffix 6 pair37 0 = true := by decide +kernel

private theorem row37 : firstRow sixth6 seventh6 6 ⟨0,1,1,4,0,0,0,0⟩ = true :=
  join (row37_0)

private def pair38 := pair sixth6 seventh6 6 ⟨0,0,2,4,0,0,0,0⟩

private theorem row38_0 : suffix 6 pair38 0 = true := by decide +kernel

private theorem row38 : firstRow sixth6 seventh6 6 ⟨0,0,2,4,0,0,0,0⟩ = true :=
  join (row38_0)

theorem batch6_12 :
    [⟨1,0,1,4,0,0,0,0⟩, ⟨0,1,1,4,0,0,0,0⟩, ⟨0,0,2,4,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row36, row37, row38, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
