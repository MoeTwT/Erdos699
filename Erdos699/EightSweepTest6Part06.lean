module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 6, oriented free sections 19 through 21 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair18 := pair sixth6 seventh6 6 ⟨1,1,2,2,0,0,0,0⟩

private theorem row18_0 : band 6 pair18 0 119 = true := by decide +kernel
private theorem row18_119 : band 6 pair18 119 3 = true := by decide +kernel
private theorem row18_122 : band 6 pair18 122 22 = true := by decide +kernel
private theorem row18_144 : band 6 pair18 144 2 = true := by decide +kernel
private theorem row18_146 : band 6 pair18 146 1 = true := by decide +kernel
private theorem row18_147 : band 6 pair18 147 6 = true := by decide +kernel
private theorem row18_153 : band 6 pair18 153 2 = true := by decide +kernel
private theorem row18_155 : band 6 pair18 155 17 = true := by decide +kernel
private theorem row18_172 : suffix 6 pair18 172 = true := by decide +kernel

private theorem row18 : firstRow sixth6 seventh6 6 ⟨1,1,2,2,0,0,0,0⟩ = true :=
  join (stitch row18_0 (stitch row18_119 (stitch row18_122 (stitch row18_144 (stitch row18_146 (stitch row18_147 (stitch row18_153 (stitch row18_155 (row18_172)))))))))

private def pair19 := pair sixth6 seventh6 6 ⟨0,2,2,2,0,0,0,0⟩

private theorem row19_0 : band 6 pair19 0 156 = true := by decide +kernel
private theorem row19_156 : suffix 6 pair19 156 = true := by decide +kernel

private theorem row19 : firstRow sixth6 seventh6 6 ⟨0,2,2,2,0,0,0,0⟩ = true :=
  join (stitch row19_0 (row19_156))

private def pair20 := pair sixth6 seventh6 6 ⟨1,0,3,2,0,0,0,0⟩

private theorem row20_0 : band 6 pair20 0 147 = true := by decide +kernel
private theorem row20_147 : band 6 pair20 147 40 = true := by decide +kernel
private theorem row20_187 : suffix 6 pair20 187 = true := by decide +kernel

private theorem row20 : firstRow sixth6 seventh6 6 ⟨1,0,3,2,0,0,0,0⟩ = true :=
  join (stitch row20_0 (stitch row20_147 (row20_187)))

theorem batch6_06 :
    [⟨1,1,2,2,0,0,0,0⟩, ⟨0,2,2,2,0,0,0,0⟩, ⟨1,0,3,2,0,0,0,0⟩].all
      (firstRow sixth6 seventh6 6) = true := by
  simp only [List.all_cons, List.all_nil, row18, row19, row20, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
