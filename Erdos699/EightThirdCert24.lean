module

public import Erdos699.EightThirdCheck

/-! # The two positions of a missing third-row mark in degree 24 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private def c242_0 : Tree :=
  (.leaf ⟨1,1,0,[-39,-28,-20,-13,1,-1,0,26],[(0,20),(1,14),(2,5),(3,5),(4,20),(5,10),(6,10),(7,5),(8,14),(9,39),(10,54),(11,31)]⟩)

private theorem c242_0_ok : check 24 2 ⟨5,7,7,8⟩ [] [] c242_0 = true := by
  decide +kernel

private def c242_1 : Tree :=
  (.leaf ⟨1,2,0,[-70,-50,-34,-25,1,-1,0,49],[(0,34),(1,23),(2,7),(3,8),(4,34),(5,16),(6,16),(7,9),(8,24),(9,66),(10,96),(11,51)]⟩)

private theorem c242_1_ok : check 24 2 ⟨6,7,7,7⟩ [] [] c242_1 = true := by
  decide +kernel

private def c242_2 : Tree :=
  (.leaf ⟨1,1,0,[-33,-23,-15,-12,0,0,0,24],[(0,15),(1,10),(2,3),(3,3),(4,15),(5,7),(6,7),(7,4),(8,10),(9,32),(10,42),(11,22)]⟩)

private theorem c242_2_ok : check 24 2 ⟨6,8,6,7⟩ [] [] c242_2 = true := by
  decide +kernel

private def c242_3 : Tree :=
  (.leaf ⟨1,5,0,[-230,-172,-122,-85,9,-6,1,114],[(0,122),(1,94),(2,46),(3,37),(4,124),(5,76),(6,68),(7,38),(8,105),(9,248),(10,286),(11,200)]⟩)

private theorem c242_3_ok : check 24 2 ⟨7,9,4,9⟩ [] [] c242_3 = true := by
  decide +kernel

private def c242_4 : Tree :=
  (.leaf ⟨1,2,0,[-82,-59,-43,-27,4,-3,0,52],[(0,43),(1,29),(2,12),(3,12),(4,43),(5,21),(6,21),(7,13),(8,33),(9,77),(10,122),(11,63)]⟩)

private theorem c242_4_ok : check 24 2 ⟨8,5,9,6⟩ [] [] c242_4 = true := by
  decide +kernel

private def c242_5 : Tree :=
  (.leaf ⟨1,1,0,[-31,-21,-15,-10,0,0,0,27],[(0,15),(1,8),(2,1),(3,3),(4,14),(5,4),(6,6),(7,3),(8,10),(9,24),(10,48),(11,16)]⟩)

private theorem c242_5_ok : check 24 2 ⟨8,5,10,4⟩ [] [] c242_5 = true := by
  decide +kernel

private def c242_6 : Tree :=
  (.leaf ⟨1,1,0,[-37,-26,-18,-14,1,-1,0,24],[(0,18),(1,13),(2,5),(3,5),(4,19),(5,9),(6,9),(7,5),(8,15),(9,35),(10,53),(11,27)]⟩)

private theorem c242_6_ok : check 24 2 ⟨8,6,8,6⟩ [] [] c242_6 = true := by
  decide +kernel

theorem reject24_2 {μ : GridPt → ℕ} (h : Frame 24 2 μ)
    (hm : High.Extended.Orders 24 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c242_0_ok
  · exact root_reject h hm c242_1_ok
  · exact root_reject h hm c242_2_ok
  · exact root_reject h hm c242_3_ok
  · exact root_reject h hm c242_4_ok
  · exact root_reject h hm c242_5_ok
  · exact root_reject h hm c242_6_ok

private def c243_0 : Tree :=
  (.leaf ⟨1,4,0,[-188,-154,-106,-57,11,-9,1,125],[(0,106),(1,81),(2,56),(3,7),(4,83),(5,76),(6,57),(7,33),(8,81),(9,196),(10,246),(11,171)]⟩)

private theorem c243_0_ok : check 24 3 ⟨5,7,7,8⟩ [] [] c243_0 = true := by
  decide +kernel

private def c243_1 : Tree :=
  (.leaf ⟨1,1,0,[-40,-33,-21,-13,1,-1,0,30],[(0,21),(1,16),(2,11),(4,16),(5,15),(6,11),(7,7),(8,17),(9,40),(10,51),(11,33)]⟩)

private theorem c243_1_ok : check 24 3 ⟨6,7,7,7⟩ [] [] c243_1 = true := by
  decide +kernel

private def c243_2 : Tree :=
  (.leaf ⟨1,6,0,[-243,-198,-126,-74,9,-9,1,188],[(0,126),(1,93),(2,66),(4,94),(5,93),(6,66),(7,40),(8,94),(9,243),(10,291),(11,198)]⟩)

private theorem c243_2_ok : check 24 3 ⟨6,8,6,7⟩ [] [] c243_2 = true := by
  decide +kernel

private def c243_3 : Tree :=
  (.leaf ⟨1,3,0,[-179,-149,-107,-49,13,-11,1,109],[(0,107),(1,83),(2,61),(3,16),(4,81),(5,80),(6,59),(7,36),(8,87),(9,199),(10,212),(11,172)]⟩)

private theorem c243_3_ok : check 24 3 ⟨7,9,4,9⟩ [] [] c243_3 = true := by
  decide +kernel

private def c243_4 : Tree :=
  (.leaf ⟨1,4,0,[-187,-154,-106,-56,10,-9,1,125],[(0,106),(1,78),(2,56),(3,7),(4,82),(5,76),(6,56),(7,33),(8,86),(9,184),(10,260),(11,162)]⟩)

private theorem c243_4_ok : check 24 3 ⟨8,5,9,6⟩ [] [] c243_4 = true := by
  decide +kernel

private def c243_5 : Tree :=
  (.leaf ⟨1,1,0,[-37,-29,-19,-12,1,-1,0,27],[(0,19),(1,13),(2,9),(4,14),(5,13),(6,9),(7,5),(8,15),(9,33),(10,54),(11,28)]⟩)

private theorem c243_5_ok : check 24 3 ⟨8,5,10,4⟩ [] [] c243_5 = true := by
  decide +kernel

private def c243_6 : Tree :=
  (.leaf ⟨1,5,0,[-205,-171,-111,-61,9,-9,1,154],[(0,111),(1,79),(2,56),(3,2),(4,83),(5,80),(6,59),(7,35),(8,90),(9,202),(10,274),(11,169)]⟩)

private theorem c243_6_ok : check 24 3 ⟨8,6,8,6⟩ [] [] c243_6 = true := by
  decide +kernel

theorem reject24_3 {μ : GridPt → ℕ} (h : Frame 24 3 μ)
    (hm : High.Extended.Orders 24 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c243_0_ok
  · exact root_reject h hm c243_1_ok
  · exact root_reject h hm c243_2_ok
  · exact root_reject h hm c243_3_ok
  · exact root_reject h hm c243_4_ok
  · exact root_reject h hm c243_5_ok
  · exact root_reject h hm c243_6_ok

end Erdos699.Peaks.Eight.Quint.Geo.Third
