module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 10 through 12 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair9 := pair sixth6 seventh6 6 ⟨1,0,4,1,0,0,0,0⟩

private theorem row9_0 : band 6 pair9 0 172 = true := by decide +kernel
private theorem row9_172 : suffix 6 pair9 172 = true := by decide +kernel

private theorem row9 : firstRow sixth6 seventh6 6 ⟨1,0,4,1,0,0,0,0⟩ = true :=
  join (stitch row9_0 (row9_172))

private def pair10 := pair sixth6 seventh6 6 ⟨0,1,4,1,0,0,0,0⟩

private theorem row10_0 : suffix 6 pair10 0 = true := by decide +kernel

private theorem row10 : firstRow sixth6 seventh6 6 ⟨0,1,4,1,0,0,0,0⟩ = true :=
  join (row10_0)

private def pair11 := pair sixth6 seventh6 6 ⟨0,0,5,1,0,0,0,0⟩

private theorem row11_0 : suffix 6 pair11 0 = true := by decide +kernel

private theorem row11 : firstRow sixth6 seventh6 6 ⟨0,0,5,1,0,0,0,0⟩ = true :=
  join (row11_0)

theorem batch6_03 :
    [⟨1,0,4,1,0,0,0,0⟩, ⟨0,1,4,1,0,0,0,0⟩, ⟨0,0,5,1,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row9, row10, row11, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
