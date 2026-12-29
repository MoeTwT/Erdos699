module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 28 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair27 := pair sixth6 seventh6 6 ⟨2,0,1,3,0,0,0,0⟩

private theorem row27_0 : band 6 pair27 0 113 = true := by decide +kernel
private theorem row27_113 : band 6 pair27 113 14 = true := by decide +kernel
private theorem row27_127 : suffix 6 pair27 127 = true := by decide +kernel

private theorem row27 : firstRow sixth6 seventh6 6 ⟨2,0,1,3,0,0,0,0⟩ = true :=
  join (stitch row27_0 (stitch row27_113 (row27_127)))

private def pair28 := pair sixth6 seventh6 6 ⟨1,1,1,3,0,0,0,0⟩

private theorem row28_0 : band 6 pair28 0 127 = true := by decide +kernel
private theorem row28_127 : band 6 pair28 127 35 = true := by decide +kernel
private theorem row28_162 : suffix 6 pair28 162 = true := by decide +kernel

private theorem row28 : firstRow sixth6 seventh6 6 ⟨1,1,1,3,0,0,0,0⟩ = true :=
  join (stitch row28_0 (stitch row28_127 (row28_162)))

private def pair29 := pair sixth6 seventh6 6 ⟨0,2,1,3,0,0,0,0⟩

private theorem row29_0 : band 6 pair29 0 159 = true := by decide +kernel
private theorem row29_159 : suffix 6 pair29 159 = true := by decide +kernel

private theorem row29 : firstRow sixth6 seventh6 6 ⟨0,2,1,3,0,0,0,0⟩ = true :=
  join (stitch row29_0 (row29_159))

theorem batch6_09 :
    [⟨2,0,1,3,0,0,0,0⟩, ⟨1,1,1,3,0,0,0,0⟩, ⟨0,2,1,3,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row27, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
