module

public import Erdos699.EightDoubleTable7
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreRapid

/-! # Degree 7, oriented free sections 28 through 30 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair27 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨1,3,0,3,0,0,0,0⟩

private theorem row27_0 : band 7 pair27 0 173 = true := by decide +kernel
private theorem row27_173 : band 7 pair27 173 11 = true := by decide +kernel
private theorem row27_184 : suffix 7 pair27 184 = true := by decide +kernel

private theorem row27 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨1,3,0,3,0,0,0,0⟩ = true :=
  checked_row (stitch row27_0 (stitch row27_173 (row27_184)))

private def pair28 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨0,4,0,3,0,0,0,0⟩

private theorem row28_0 : suffix 7 pair28 0 = true := by decide +kernel

private theorem row28 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨0,4,0,3,0,0,0,0⟩ = true :=
  checked_row (row28_0)

private def pair29 := testPair sixth7 seventh7 7 (rapidOccupied 7) ⟨3,0,1,3,0,0,0,0⟩

private theorem row29_0 : band 7 pair29 0 143 = true := by decide +kernel
private theorem row29_143 : band 7 pair29 143 42 = true := by decide +kernel
private theorem row29_185 : suffix 7 pair29 185 = true := by decide +kernel

private theorem row29 : scanOne sixth7 seventh7 7 (rapidOccupied 7) ⟨3,0,1,3,0,0,0,0⟩ = true :=
  checked_row (stitch row29_0 (stitch row29_143 (row29_185)))

theorem batch7_09 :
    [⟨1,3,0,3,0,0,0,0⟩, ⟨0,4,0,3,0,0,0,0⟩, ⟨3,0,1,3,0,0,0,0⟩].all
      (scanOne sixth7 seventh7 7 (rapidOccupied 7)) = true := by
  simp only [List.all_cons, List.all_nil, row27, row28, row29, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
