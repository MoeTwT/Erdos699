module

public import Erdos699.EightThirdCheck

/-! # The two positions of a missing third-row mark in degree 26 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private def c262_0 : Tree :=
  (.leaf ⟨1,1,0,[-34,-24,-16,-13,0,0,0,26],[(0,16),(1,11),(2,3),(3,3),(4,15),(5,7),(6,8),(7,4),(8,11),(9,32),(10,46),(11,24)]⟩)

private theorem c262_0_ok : check 26 2 ⟨6,8,7,8⟩ [] [] c262_0 = true := by
  decide +kernel

private def c262_1 : Tree :=
  (.leaf ⟨1,3,0,[-100,-66,-42,-39,-2,1,0,82],[(0,42),(1,29),(2,3),(3,8),(4,42),(5,17),(6,21),(7,9),(8,29),(9,88),(10,126),(11,63)]⟩)

private theorem c262_1_ok : check 26 2 ⟨7,8,7,7⟩ [] [] c262_1 = true := by
  decide +kernel

private def c262_2 : Tree :=
  (.leaf ⟨1,1,0,[-40,-29,-19,-15,0,0,0,26],[(0,19),(1,14),(2,5),(3,5),(4,19),(5,10),(6,9),(7,6),(8,15),(9,39),(10,50),(11,30)]⟩)

private theorem c262_2_ok : check 26 2 ⟨7,9,6,8⟩ [] [] c262_2 = true := by
  decide +kernel

private def c262_3 : Tree :=
  (.leaf ⟨1,1,0,[-41,-28,-20,-15,0,0,0,26],[(0,20),(1,13),(2,5),(3,6),(4,20),(5,10),(6,10),(7,6),(8,15),(9,37),(10,55),(11,29)]⟩)

private theorem c262_3_ok : check 26 2 ⟨8,7,8,7⟩ [] [] c262_3 = true := by
  decide +kernel

private def c262_4 : Tree :=
  (.leaf ⟨1,1,0,[-38,-26,-18,-13,1,-1,0,27],[(0,18),(1,12),(2,3),(3,4),(4,19),(5,8),(6,9),(7,5),(8,14),(9,33),(10,57),(11,26)]⟩)

private theorem c262_4_ok : check 26 2 ⟨9,5,10,6⟩ [] [] c262_4 = true := by
  decide +kernel

private def c262_5 : Tree :=
  (.leaf ⟨1,1,0,[-44,-31,-21,-15,0,0,0,29],[(0,23),(1,14),(2,5),(3,6),(4,24),(5,11),(6,10),(7,6),(8,17),(9,40),(10,69),(11,31)]⟩)

private theorem c262_5_ok : check 26 2 ⟨9,5,11,5⟩ [] [] c262_5 = true := by
  decide +kernel

private def c262_6 : Tree :=
  (.leaf ⟨1,1,0,[-37,-27,-18,-12,1,-1,0,29],[(0,19),(1,11),(2,3),(3,4),(4,18),(5,7),(6,9),(7,5),(8,13),(9,32),(10,58),(11,22)]⟩)

private theorem c262_6_ok : check 26 2 ⟨10,5,11,4⟩ [] [] c262_6 = true := by
  decide +kernel

theorem reject26_2 {μ : GridPt → ℕ} (h : Frame 26 2 μ)
    (hm : High.Extended.Orders 26 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c262_0_ok
  · exact root_reject h hm c262_1_ok
  · exact root_reject h hm c262_2_ok
  · exact root_reject h hm c262_3_ok
  · exact root_reject h hm c262_4_ok
  · exact root_reject h hm c262_5_ok
  · exact root_reject h hm c262_6_ok

private def c263_0 : Tree :=
  (.leaf ⟨1,4,0,[-177,-145,-101,-51,10,-9,1,132],[(0,95),(1,69),(2,50),(4,73),(5,70),(6,52),(7,28),(8,76),(9,182),(10,224),(11,155)]⟩)

private theorem c263_0_ok : check 26 3 ⟨6,8,7,8⟩ [] [] c263_0 = true := by
  decide +kernel

private def c263_1 : Tree :=
  (.leaf ⟨1,4,0,[-162,-129,-89,-51,10,-9,1,123],[(0,81),(1,58),(2,41),(4,63),(5,63),(6,42),(7,25),(8,66),(9,160),(10,200),(11,129)]⟩)

private theorem c263_1_ok : check 26 3 ⟨7,8,7,7⟩ [] [] c263_1 = true := by
  decide +kernel

private def c263_2 : Tree :=
  (.leaf ⟨1,4,0,[-186,-154,-103,-55,10,-9,1,137],[(0,98),(1,75),(2,54),(3,4),(4,75),(5,75),(6,55),(7,32),(8,83),(9,190),(10,221),(11,161)]⟩)

private theorem c263_2_ok : check 26 3 ⟨7,9,6,8⟩ [] [] c263_2 = true := by
  decide +kernel

private def c263_3 : Tree :=
  (.leaf ⟨1,5,0,[-229,-192,-124,-70,8,-9,1,169],[(0,122),(1,91),(2,64),(3,2),(4,96),(5,91),(6,69),(7,37),(8,101),(9,227),(10,297),(11,193)]⟩)

private theorem c263_3_ok : check 26 3 ⟨8,7,8,7⟩ [] [] c263_3 = true := by
  decide +kernel

private def c263_4 : Tree :=
  (.leaf ⟨1,4,0,[-171,-141,-97,-54,10,-9,1,122],[(0,93),(1,65),(2,44),(3,2),(4,73),(5,66),(6,48),(7,30),(8,74),(9,167),(10,246),(11,141)]⟩)

private theorem c263_4_ok : check 26 3 ⟨9,5,10,6⟩ [] [] c263_4 = true := by
  decide +kernel

private def c263_5 : Tree :=
  (.leaf ⟨1,1,0,[-45,-37,-25,-14,2,-2,0,32],[(0,25),(1,17),(2,12),(3,1),(4,19),(5,18),(6,13),(7,8),(8,20),(9,43),(10,66),(11,37)]⟩)

private theorem c263_5_ok : check 26 3 ⟨9,5,11,5⟩ [] [] c263_5 = true := by
  decide +kernel

private def c263_6 : Tree :=
  (.leaf ⟨1,1,0,[-43,-35,-23,-13,2,-2,0,31],[(0,23),(1,15),(2,11),(4,18),(5,16),(6,12),(7,8),(8,19),(9,41),(10,63),(11,33)]⟩)

private theorem c263_6_ok : check 26 3 ⟨10,5,11,4⟩ [] [] c263_6 = true := by
  decide +kernel

theorem reject26_3 {μ : GridPt → ℕ} (h : Frame 26 3 μ)
    (hm : High.Extended.Orders 26 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c263_0_ok
  · exact root_reject h hm c263_1_ok
  · exact root_reject h hm c263_2_ok
  · exact root_reject h hm c263_3_ok
  · exact root_reject h hm c263_4_ok
  · exact root_reject h hm c263_5_ok
  · exact root_reject h hm c263_6_ok

end Erdos699.Peaks.Eight.Quint.Geo.Third
