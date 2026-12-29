module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 34 through 36 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair33 := pair sixth7 seventh7 7 ⟨2,0,2,3,0,0,0,0⟩

private theorem row33_0 : band 7 pair33 0 168 = true := by decide +kernel
private theorem row33_168 : band 7 pair33 168 8 = true := by decide +kernel
private theorem row33_176 : band 7 pair33 176 38 = true := by decide +kernel
private theorem row33_214 : band 7 pair33 214 17 = true := by decide +kernel
private theorem row33_231 : suffix 7 pair33 231 = true := by decide +kernel

private theorem row33 : firstRow sixth7 seventh7 7 ⟨2,0,2,3,0,0,0,0⟩ = true :=
  join (stitch row33_0 (stitch row33_168 (stitch row33_176 (stitch row33_214 (row33_231)))))

private def pair34 := pair sixth7 seventh7 7 ⟨1,1,2,3,0,0,0,0⟩

private theorem row34_0 : band 7 pair34 0 183 = true := by decide +kernel
private theorem row34_183 : band 7 pair34 183 46 = true := by decide +kernel
private theorem row34_229 : band 7 pair34 229 12 = true := by decide +kernel
private theorem row34_241 : suffix 7 pair34 241 = true := by decide +kernel

private theorem row34 : firstRow sixth7 seventh7 7 ⟨1,1,2,3,0,0,0,0⟩ = true :=
  join (stitch row34_0 (stitch row34_183 (stitch row34_229 (row34_241))))

private def pair35 := pair sixth7 seventh7 7 ⟨0,2,2,3,0,0,0,0⟩

private theorem row35_0 : band 7 pair35 0 217 = true := by decide +kernel
private theorem row35_217 : suffix 7 pair35 217 = true := by decide +kernel

private theorem row35 : firstRow sixth7 seventh7 7 ⟨0,2,2,3,0,0,0,0⟩ = true :=
  join (stitch row35_0 (row35_217))

theorem batch7_11 :
    [⟨2,0,2,3,0,0,0,0⟩, ⟨1,1,2,3,0,0,0,0⟩, ⟨0,2,2,3,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row33, row34, row35, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
