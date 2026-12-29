module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightSweep

/-! # Degree 7, oriented free sections 28 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair27 := pair sixth7 seventh7 7 ⟨1,3,0,3,0,0,0,0⟩

private theorem row27_0 : band 7 pair27 0 160 = true := by decide +kernel
private theorem row27_160 : band 7 pair27 160 14 = true := by decide +kernel
private theorem row27_174 : band 7 pair27 174 8 = true := by decide +kernel
private theorem row27_182 : band 7 pair27 182 32 = true := by decide +kernel
private theorem row27_214 : band 7 pair27 214 27 = true := by decide +kernel
private theorem row27_241 : suffix 7 pair27 241 = true := by decide +kernel

private theorem row27 : firstRow sixth7 seventh7 7 ⟨1,3,0,3,0,0,0,0⟩ = true :=
  join (stitch row27_0 (stitch row27_160 (stitch row27_174 (stitch row27_182 (stitch row27_214 (row27_241))))))

private def pair28 := pair sixth7 seventh7 7 ⟨0,4,0,3,0,0,0,0⟩

private theorem row28_0 : suffix 7 pair28 0 = true := by decide +kernel

private theorem row28 : firstRow sixth7 seventh7 7 ⟨0,4,0,3,0,0,0,0⟩ = true :=
  join (row28_0)

private def pair29 := pair sixth7 seventh7 7 ⟨3,0,1,3,0,0,0,0⟩

private theorem row29_0 : band 7 pair29 0 93 = true := by decide +kernel
private theorem row29_93 : band 7 pair29 93 67 = true := by decide +kernel
private theorem row29_160 : band 7 pair29 160 13 = true := by decide +kernel
private theorem row29_173 : band 7 pair29 173 56 = true := by decide +kernel
private theorem row29_229 : suffix 7 pair29 229 = true := by decide +kernel

private theorem row29 : firstRow sixth7 seventh7 7 ⟨3,0,1,3,0,0,0,0⟩ = true :=
  join (stitch row29_0 (stitch row29_93 (stitch row29_160 (stitch row29_173 (row29_229)))))

theorem batch7_09 :
    [⟨1,3,0,3,0,0,0,0⟩, ⟨0,4,0,3,0,0,0,0⟩, ⟨3,0,1,3,0,0,0,0⟩].all
      (firstRow sixth7 seventh7 7) = true := by
  simp only [List.all_cons, List.all_nil, row27, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
