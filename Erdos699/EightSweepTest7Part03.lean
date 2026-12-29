module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 10 through 12 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair9 := pair sixth7 seventh7 7 ⟨0,2,4,1,0,0,0,0⟩

private theorem row9_0 : band 7 pair9 0 225 = true := by decide +kernel
private theorem row9_225 : band 7 pair9 225 9 = true := by decide +kernel
private theorem row9_234 : band 7 pair9 234 25 = true := by decide +kernel
private theorem row9_259 : band 7 pair9 259 4 = true := by decide +kernel
private theorem row9_263 : suffix 7 pair9 263 = true := by decide +kernel

private theorem row9 : firstRow sixth7 seventh7 7 ⟨0,2,4,1,0,0,0,0⟩ = true :=
  join (stitch row9_0 (stitch row9_225 (stitch row9_234 (stitch row9_259 (row9_263)))))

private def pair10 := pair sixth7 seventh7 7 ⟨1,0,5,1,0,0,0,0⟩

private theorem row10_0 : band 7 pair10 0 239 = true := by decide +kernel
private theorem row10_239 : suffix 7 pair10 239 = true := by decide +kernel

private theorem row10 : firstRow sixth7 seventh7 7 ⟨1,0,5,1,0,0,0,0⟩ = true :=
  join (stitch row10_0 (row10_239))

private def pair11 := pair sixth7 seventh7 7 ⟨0,1,5,1,0,0,0,0⟩

private theorem row11_0 : band 7 pair11 0 278 = true := by decide +kernel
private theorem row11_278 : suffix 7 pair11 278 = true := by decide +kernel

private theorem row11 : firstRow sixth7 seventh7 7 ⟨0,1,5,1,0,0,0,0⟩ = true :=
  join (stitch row11_0 (row11_278))

theorem batch7_03 :
    [⟨0,2,4,1,0,0,0,0⟩, ⟨1,0,5,1,0,0,0,0⟩, ⟨0,1,5,1,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row9, row10, row11, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
