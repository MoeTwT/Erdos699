module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 34 through 36 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair33 := pair sixth6 seventh6 6 ⟨2,0,0,4,0,0,0,0⟩

private theorem row33_0 : suffix 6 pair33 0 = true := by decide +kernel

private theorem row33 : firstRow sixth6 seventh6 6 ⟨2,0,0,4,0,0,0,0⟩ = true :=
  join (row33_0)

private def pair34 := pair sixth6 seventh6 6 ⟨1,1,0,4,0,0,0,0⟩

private theorem row34_0 : suffix 6 pair34 0 = true := by decide +kernel

private theorem row34 : firstRow sixth6 seventh6 6 ⟨1,1,0,4,0,0,0,0⟩ = true :=
  join (row34_0)

private def pair35 := pair sixth6 seventh6 6 ⟨0,2,0,4,0,0,0,0⟩

private theorem row35_0 : suffix 6 pair35 0 = true := by decide +kernel

private theorem row35 : firstRow sixth6 seventh6 6 ⟨0,2,0,4,0,0,0,0⟩ = true :=
  join (row35_0)

theorem batch6_11 :
    [⟨2,0,0,4,0,0,0,0⟩, ⟨1,1,0,4,0,0,0,0⟩, ⟨0,2,0,4,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row33, row34, row35, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
