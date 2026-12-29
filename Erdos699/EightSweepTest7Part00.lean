module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 1 through 3 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair0 := pair sixth7 seventh7 7 ⟨0,3,4,0,0,0,0,0⟩

private theorem row0_0 : band 7 pair0 0 224 = true := by decide +kernel
private theorem row0_224 : band 7 pair0 224 7 = true := by decide +kernel
private theorem row0_231 : band 7 pair0 231 31 = true := by decide +kernel
private theorem row0_262 : suffix 7 pair0 262 = true := by decide +kernel

private theorem row0 : firstRow sixth7 seventh7 7 ⟨0,3,4,0,0,0,0,0⟩ = true :=
  join (stitch row0_0 (stitch row0_224 (stitch row0_231 (row0_262))))

private def pair1 := pair sixth7 seventh7 7 ⟨0,2,5,0,0,0,0,0⟩

private theorem row1_0 : band 7 pair1 0 262 = true := by decide +kernel
private theorem row1_262 : suffix 7 pair1 262 = true := by decide +kernel

private theorem row1 : firstRow sixth7 seventh7 7 ⟨0,2,5,0,0,0,0,0⟩ = true :=
  join (stitch row1_0 (row1_262))

private def pair2 := pair sixth7 seventh7 7 ⟨0,1,6,0,0,0,0,0⟩

private theorem row2_0 : suffix 7 pair2 0 = true := by decide +kernel

private theorem row2 : firstRow sixth7 seventh7 7 ⟨0,1,6,0,0,0,0,0⟩ = true :=
  join (row2_0)

theorem batch7_00 :
    [⟨0,3,4,0,0,0,0,0⟩, ⟨0,2,5,0,0,0,0,0⟩, ⟨0,1,6,0,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row0, row1, row2, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
