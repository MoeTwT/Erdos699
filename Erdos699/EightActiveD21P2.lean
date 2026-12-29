module

public import Erdos699.EightActiveGrid

/-! # Active position certificates in degree 21 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.ActiveGrid
open Cut.Active
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000

private def a21_4 : Tree :=
  (branch 7 4
    (.done ⟨1,[-12,-10,-8,-10],[(0,2),(1,2),(2,2),(4,2),(5,2),(6,2),(8,8),(9,10),(10,10),(11,10)],[(0,8),(1,12)]⟩)
    (.done ⟨15,[-374,-280,-280,-146,48,-28,4],[(0,180),(1,140),(2,96),(3,44),(4,180),(5,140),(6,96),(7,44),(8,240),(9,420),(10,460),(11,376)],[(0,190),(1,220)]⟩))

theorem a21_4_reject {μ : GridPt → ℕ} (h : Frame 21 μ)
    (hm : Nine.Quad.LE ⟨6,8,4,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=a21_4) (by decide +kernel)

private def a21_5 : Tree :=
  (.done ⟨8,[-154,-117,-106,-85,10,-6,1],[(0,59),(1,43),(2,29),(3,14),(4,59),(5,43),(6,29),(7,14),(8,90),(9,149),(10,246),(11,134)],[(0,91)]⟩)

theorem a21_5_reject {μ : GridPt → ℕ} (h : Frame 21 μ)
    (hm : Nine.Quad.LE ⟨7,4,9,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=a21_5) (by decide +kernel)

private def a21_6 : Tree :=
  (.done ⟨10,[-137,-106,-90,-79,9,-5,1],[(0,30),(1,23),(2,16),(3,7),(4,30),(5,23),(6,16),(7,7),(8,83),(9,113),(10,220),(11,106)],[(0,120)]⟩)

theorem a21_6_reject {μ : GridPt → ℕ} (h : Frame 21 μ)
    (hm : Nine.Quad.LE ⟨8,4,9,3⟩ (Third.orders μ)) : False :=
  reject h hm (p:=a21_6) (by decide +kernel)

end Erdos699.Peaks.Eight.Quint.Geo.ActiveGrid
