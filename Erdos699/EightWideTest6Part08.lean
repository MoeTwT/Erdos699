module

public import Erdos699.EightDoubleTable6
public import Erdos699.EightWideBlocks
public import Erdos699.EightMoreFast

/-! # Degree 6, oriented free sections 17 through 18 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 150000000

private def pair16 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,1,2,0,0,0,0⟩

private theorem row16_0 : band 6 pair16 0 52 = true := by decide +kernel
private theorem row16_52 : band 6 pair16 52 52 = true := by decide +kernel
private theorem row16_104 : band 6 pair16 104 52 = true := by decide +kernel
private theorem row16_156 : suffix 6 pair16 156 = true := by decide +kernel

private theorem row16 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨0,3,1,2,0,0,0,0⟩ = true :=
  checked_row (stitch row16_0 (stitch row16_52 (stitch row16_104 (row16_156))))

private def pair17 := testPair sixth6 seventh6 6 (fastOccupied 6) ⟨2,0,2,2,0,0,0,0⟩

private theorem row17_0 : band 6 pair17 0 52 = true := by decide +kernel
private theorem row17_52 : band 6 pair17 52 52 = true := by decide +kernel
private theorem row17_104 : band 6 pair17 104 52 = true := by decide +kernel
private theorem row17_156 : suffix 6 pair17 156 = true := by decide +kernel

private theorem row17 : scanOne sixth6 seventh6 6 (fastOccupied 6) ⟨2,0,2,2,0,0,0,0⟩ = true :=
  checked_row (stitch row17_0 (stitch row17_52 (stitch row17_104 (row17_156))))

theorem batch6_08 :
    [⟨0,3,1,2,0,0,0,0⟩, ⟨2,0,2,2,0,0,0,0⟩].all
      (scanOne sixth6 seventh6 6 (fastOccupied 6)) = true := by
  simp only [List.all_cons, List.all_nil, row16, row17, Bool.true_and]

end Erdos699.Peaks.Eight.Quint.Wide
