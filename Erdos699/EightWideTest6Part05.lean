module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 11 through 12 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair10 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,4,1,0,0,0,0⟩

private theorem row10_0 : band 6 pair10 0 52 = true := by decide +kernel
private theorem row10_52 : band 6 pair10 52 52 = true := by decide +kernel
private theorem row10_104 : band 6 pair10 104 52 = true := by decide +kernel
private theorem row10_156 : suffix 6 pair10 156 = true := by decide +kernel

private theorem row10 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,1,4,1,0,0,0,0⟩ = true :=
  checked_row (stitch row10_0 (stitch row10_52 (stitch row10_104 (row10_156))))

private def pair11 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,5,1,0,0,0,0⟩

private theorem row11_0 : band 6 pair11 0 52 = true := by decide +kernel
private theorem row11_52 : band 6 pair11 52 52 = true := by decide +kernel
private theorem row11_104 : band 6 pair11 104 52 = true := by decide +kernel
private theorem row11_156 : suffix 6 pair11 156 = true := by decide +kernel

private theorem row11 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,0,5,1,0,0,0,0⟩ = true :=
  checked_row (stitch row11_0 (stitch row11_52 (stitch row11_104 (row11_156))))

theorem batch6_05 :
    [⟨0,1,4,1,0,0,0,0⟩, ⟨0,0,5,1,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row10, row11, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
