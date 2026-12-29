module

public import Erdos699.EightActiveGrid

/-! # Active position certificates in degree 22 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.ActiveGrid
open Cut.Active
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000

private def a22_4 : Tree :=
  (.done ⟨9,[-163,-126,-112,-93,9,-5,1],[(0,58),(1,43),(2,28),(3,15),(4,58),(5,43),(6,28),(7,15),(8,97),(9,156),(10,261),(11,141)],[(0,108)]⟩)

theorem a22_4_reject {μ : GridPt → ℕ} (h : Frame 22 μ)
    (hm : Nine.Quad.LE ⟨7,5,9,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=a22_4) (by decide +kernel)

private def a22_5 : Tree :=
  (.done ⟨1,[-15,-12,-10,-9],[(0,4),(1,3),(2,2),(3,1),(4,4),(5,3),(6,2),(7,1),(8,9),(9,13),(10,24),(11,12)],[(0,12)]⟩)

theorem a22_5_reject {μ : GridPt → ℕ} (h : Frame 22 μ)
    (hm : Nine.Quad.LE ⟨8,4,9,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=a22_5) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.ActiveGrid
