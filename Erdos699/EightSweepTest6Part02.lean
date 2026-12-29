module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 7 through 9 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair6 := pair sixth6 seventh6 6 ⟨0,3,2,1,0,0,0,0⟩

private theorem row6_0 : band 6 pair6 0 146 = true := by decide +kernel
private theorem row6_146 : band 6 pair6 146 26 = true := by decide +kernel
private theorem row6_172 : suffix 6 pair6 172 = true := by decide +kernel

private theorem row6 : firstRow sixth6 seventh6 6 ⟨0,3,2,1,0,0,0,0⟩ = true :=
  join (stitch row6_0 (stitch row6_146 (row6_172)))

private def pair7 := pair sixth6 seventh6 6 ⟨1,1,3,1,0,0,0,0⟩

private theorem row7_0 : band 6 pair7 0 120 = true := by decide +kernel
private theorem row7_120 : band 6 pair7 120 23 = true := by decide +kernel
private theorem row7_143 : band 6 pair7 143 9 = true := by decide +kernel
private theorem row7_152 : band 6 pair7 152 2 = true := by decide +kernel
private theorem row7_154 : suffix 6 pair7 154 = true := by decide +kernel

private theorem row7 : firstRow sixth6 seventh6 6 ⟨1,1,3,1,0,0,0,0⟩ = true :=
  join (stitch row7_0 (stitch row7_120 (stitch row7_143 (stitch row7_152 (row7_154)))))

private def pair8 := pair sixth6 seventh6 6 ⟨0,2,3,1,0,0,0,0⟩

private theorem row8_0 : band 6 pair8 0 146 = true := by decide +kernel
private theorem row8_146 : band 6 pair8 146 8 = true := by decide +kernel
private theorem row8_154 : band 6 pair8 154 18 = true := by decide +kernel
private theorem row8_172 : suffix 6 pair8 172 = true := by decide +kernel

private theorem row8 : firstRow sixth6 seventh6 6 ⟨0,2,3,1,0,0,0,0⟩ = true :=
  join (stitch row8_0 (stitch row8_146 (stitch row8_154 (row8_172))))

theorem batch6_02 :
    [⟨0,3,2,1,0,0,0,0⟩, ⟨1,1,3,1,0,0,0,0⟩, ⟨0,2,3,1,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row6, row7, row8, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
