module

public import Erdos699.EightThirdCheck

/-! # The two positions of a missing third-row mark in degree 25 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private def c252_0 : Tree :=
  (.leaf ⟨1,1,0,[-41,-30,-20,-15,0,0,0,25],[(0,22),(1,15),(2,6),(3,6),(4,21),(5,11),(6,11),(7,6),(8,15),(9,42),(10,57),(11,33)]⟩)

private theorem c252_0_ok : check 25 2 ⟨5,8,7,8⟩ [] [] c252_0 = true := by
  decide +kernel

private def c252_1 : Tree :=
  (.leaf ⟨1,1,0,[-35,-24,-16,-13,0,0,0,24],[(0,16),(1,11),(2,3),(3,4),(4,16),(5,8),(6,8),(7,4),(8,11),(9,32),(10,46),(11,25)]⟩)

private theorem c252_1_ok : check 25 2 ⟨6,7,7,8⟩ [] [] c252_1 = true := by
  decide +kernel

private def c252_2 : Tree :=
  (.leaf ⟨1,1,0,[-34,-23,-15,-13,0,0,0,24],[(0,15),(1,11),(2,3),(3,4),(4,15),(5,7),(6,7),(7,4),(8,11),(9,32),(10,43),(11,24)]⟩)

private theorem c252_2_ok : check 25 2 ⟨6,8,6,8⟩ [] [] c252_2 = true := by
  decide +kernel

private def c252_3 : Tree :=
  (.leaf ⟨1,10,0,[-298,-206,-126,-116,-8,3,-1,253],[(0,126),(1,84),(2,12),(3,26),(4,126),(5,44),(6,57),(7,32),(8,84),(9,250),(10,393),(11,188)]⟩)

private theorem c252_3_ok : check 25 2 ⟨7,7,7,7⟩ [] [] c252_3 = true := by
  decide +kernel

private def c252_4 : Tree :=
  (.leaf ⟨1,1,0,[-36,-26,-17,-14,0,0,0,24],[(0,17),(1,12),(2,4),(3,5),(4,17),(5,9),(6,9),(7,5),(8,13),(9,35),(10,44),(11,27)]⟩)

private theorem c252_4_ok : check 25 2 ⟨7,9,5,8⟩ [] [] c252_4 = true := by
  decide +kernel

private def c252_5 : Tree :=
  (.leaf ⟨1,1,0,[-32,-22,-15,-10,1,-1,0,28],[(0,15),(1,8),(2,1),(3,3),(4,14),(5,4),(6,6),(7,3),(8,10),(9,25),(10,49),(11,19)]⟩)

private theorem c252_5_ok : check 25 2 ⟨8,5,10,5⟩ [] [] c252_5 = true := by
  decide +kernel

private def c252_6 : Tree :=
  (.leaf ⟨1,1,0,[-36,-24,-18,-12,1,-1,0,28],[(0,18),(1,11),(2,2),(3,4),(4,18),(5,7),(6,8),(7,4),(8,12),(9,31),(10,58),(11,21)]⟩)

private theorem c252_6_ok : check 25 2 ⟨8,5,11,4⟩ [] [] c252_6 = true := by
  decide +kernel

private def c252_7 : Tree :=
  (.leaf ⟨1,1,0,[-39,-27,-19,-15,0,0,0,25],[(0,19),(1,13),(2,5),(3,5),(4,19),(5,10),(6,10),(7,6),(8,15),(9,36),(10,54),(11,29)]⟩)

private theorem c252_7_ok : check 25 2 ⟨8,6,8,7⟩ [] [] c252_7 = true := by
  decide +kernel

private def c252_8 : Tree :=
  (.leaf ⟨1,8,0,[-321,-228,-148,-134,-8,4,-1,194],[(0,148),(1,115),(2,49),(3,48),(4,151),(5,85),(6,82),(7,49),(8,131),(9,314),(10,364),(11,248)]⟩)

private theorem c252_8_ok : check 25 2 ⟨8,9,4,9⟩ [] [] c252_8 = true := by
  decide +kernel

theorem reject25_2 {μ : GridPt → ℕ} (h : Frame 25 2 μ)
    (hm : High.Extended.Orders 25 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c252_0_ok
  · exact root_reject h hm c252_1_ok
  · exact root_reject h hm c252_2_ok
  · exact root_reject h hm c252_3_ok
  · exact root_reject h hm c252_4_ok
  · exact root_reject h hm c252_5_ok
  · exact root_reject h hm c252_6_ok
  · exact root_reject h hm c252_7_ok
  · exact root_reject h hm c252_8_ok

private def c253_0 : Tree :=
  (.leaf ⟨1,4,0,[-190,-155,-107,-56,11,-10,1,130],[(0,107),(1,78),(2,57),(3,6),(4,83),(5,77),(6,56),(7,34),(8,83),(9,200),(10,245),(11,171)]⟩)

private theorem c253_0_ok : check 25 3 ⟨5,8,7,8⟩ [] [] c253_0 = true := by
  decide +kernel

private def c253_1 : Tree :=
  (.leaf ⟨1,5,0,[-200,-167,-107,-59,9,-9,1,156],[(0,107),(1,75),(2,54),(4,78),(5,77),(6,55),(7,32),(8,85),(9,194),(10,255),(11,172)]⟩)

private theorem c253_1_ok : check 25 3 ⟨6,7,7,8⟩ [] [] c253_1 = true := by
  decide +kernel

private def c253_2 : Tree :=
  (.leaf ⟨1,4,0,[-162,-130,-90,-45,10,-9,1,126],[(0,82),(1,59),(2,44),(4,61),(5,62),(6,46),(7,25),(8,67),(9,160),(10,191),(11,136)]⟩)

private theorem c253_2_ok : check 25 3 ⟨6,8,6,8⟩ [] [] c253_2 = true := by
  decide +kernel

private def c253_3 : Tree :=
  (.leaf ⟨1,8,0,[-314,-252,-156,-106,7,-9,1,234],[(0,156),(1,116),(2,82),(4,124),(5,116),(6,84),(7,49),(8,132),(9,304),(10,393),(11,255)]⟩)

private theorem c253_3_ok : check 25 3 ⟨7,7,7,7⟩ [] [] c253_3 = true := by
  decide +kernel

private def c253_4 : Tree :=
  (.leaf ⟨1,4,0,[-185,-145,-104,-54,12,-10,1,135],[(0,97),(1,75),(2,54),(3,4),(4,72),(5,74),(6,52),(7,32),(8,80),(9,187),(10,209),(11,158)]⟩)

private theorem c253_4_ok : check 25 3 ⟨7,9,5,8⟩ [] [] c253_4 = true := by
  decide +kernel

private def c253_5 : Tree :=
  (.leaf ⟨1,4,0,[-152,-127,-81,-50,6,-6,0,113],[(0,79),(1,55),(2,39),(4,62),(5,55),(6,39),(7,24),(8,63),(9,141),(10,221),(11,119)]⟩)

private theorem c253_5_ok : check 25 3 ⟨8,5,10,5⟩ [] [] c253_5 = true := by
  decide +kernel

private def c253_6 : Tree :=
  (.leaf ⟨1,3,0,[-115,-93,-62,-36,5,-5,0,85],[(0,62),(1,41),(2,30),(4,46),(5,41),(6,29),(7,17),(8,47),(9,105),(10,174),(11,88)]⟩)

private theorem c253_6_ok : check 25 3 ⟨8,5,11,4⟩ [] [] c253_6 = true := by
  decide +kernel

private def c253_7 : Tree :=
  (.leaf ⟨1,4,0,[-176,-146,-98,-54,9,-9,1,128],[(0,98),(1,70),(2,52),(3,4),(4,73),(5,69),(6,50),(7,30),(8,78),(9,175),(10,234),(11,155)]⟩)

private theorem c253_7_ok : check 25 3 ⟨8,6,8,7⟩ [] [] c253_7 = true := by
  decide +kernel

private def c253_8 : Tree :=
  (.leaf ⟨1,4,0,[-197,-160,-112,-59,11,-9,1,135],[(0,104),(1,83),(2,59),(3,7),(4,82),(5,83),(6,60),(7,37),(8,91),(9,206),(10,218),(11,174)]⟩)

private theorem c253_8_ok : check 25 3 ⟨8,9,4,9⟩ [] [] c253_8 = true := by
  decide +kernel

theorem reject25_3 {μ : GridPt → ℕ} (h : Frame 25 3 μ)
    (hm : High.Extended.Orders 25 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c253_0_ok
  · exact root_reject h hm c253_1_ok
  · exact root_reject h hm c253_2_ok
  · exact root_reject h hm c253_3_ok
  · exact root_reject h hm c253_4_ok
  · exact root_reject h hm c253_5_ok
  · exact root_reject h hm c253_6_ok
  · exact root_reject h hm c253_7_ok
  · exact root_reject h hm c253_8_ok

end Erdos699.Peaks.Eight.Quint.Geo.Third
