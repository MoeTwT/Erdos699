module

public import Erdos699.EightThirdCheck

/-! # The two positions of a missing third-row mark in degree 21 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private def c212_0 : Tree :=
  (.leaf ⟨1,5,0,[-194,-135,-100,-67,9,-6,1,108],[(0,105),(1,73),(2,34),(3,28),(4,103),(5,55),(6,52),(7,29),(8,73),(9,196),(10,269),(11,157)]⟩)

private theorem c212_0_ok : check 21 2 ⟨5,6,6,7⟩ [] [] c212_0 = true := by
  decide +kernel

private def c212_1 : Tree :=
  (.leaf ⟨1,3,0,[-106,-75,-53,-37,2,-2,0,64],[(0,53),(1,39),(2,16),(3,14),(4,55),(5,29),(6,26),(7,17),(8,40),(9,106),(10,138),(11,83)]⟩)

private theorem c212_1_ok : check 21 2 ⟨5,7,5,7⟩ [] [] c212_1 = true := by
  decide +kernel

private def c212_2 : Tree :=
  (.leaf ⟨1,1,0,[-29,-20,-13,-11,0,0,0,22],[(0,13),(1,9),(2,2),(3,4),(4,13),(5,6),(6,6),(7,4),(8,10),(9,26),(10,39),(11,20)]⟩)

private theorem c212_2_ok : check 21 2 ⟨6,6,6,6⟩ [] [] c212_2 = true := by
  decide +kernel

private def c212_3 : Tree :=
  (.leaf ⟨1,120,0,[-3521,-2539,-1603,-1368,-30,-9,-2,2605],[(0,1603),(1,1148),(2,301),(3,455),(4,1627),(5,779),(6,805),(7,479),(8,1259),(9,3342),(10,4430),(11,2408)]⟩)

private theorem c212_3_ok : check 21 2 ⟨6,7,5,6⟩ [] [] c212_3 = true := by
  decide +kernel

private def c212_4 : Tree :=
  (.leaf ⟨1,4,0,[-153,-112,-80,-58,4,-3,0,76],[(0,80),(1,61),(2,31),(3,24),(4,79),(5,50),(6,42),(7,25),(8,66),(9,162),(10,191),(11,130)]⟩)

private theorem c212_4_ok : check 21 2 ⟨6,8,4,7⟩ [] [] c212_4 = true := by
  decide +kernel

private def c212_5 : Tree :=
  (.leaf ⟨1,1,0,[-35,-26,-17,-12,1,-1,0,23],[(0,20),(1,12),(2,5),(3,5),(4,18),(5,8),(6,9),(7,5),(8,14),(9,32),(10,56),(11,25)]⟩)

private theorem c212_5_ok : check 21 2 ⟨7,4,9,4⟩ [] [] c212_5 = true := by
  decide +kernel

private def c212_6 : Tree :=
  (.leaf ⟨1,1,0,[-30,-21,-14,-11,0,0,0,23],[(0,15),(1,9),(2,3),(3,3),(4,14),(5,6),(6,7),(7,4),(8,11),(9,25),(10,47),(11,17)]⟩)

private theorem c212_6_ok : check 21 2 ⟨8,4,9,3⟩ [] [] c212_6 = true := by
  decide +kernel

theorem reject21_2 {μ : GridPt → ℕ} (h : Frame 21 2 μ)
    (hm : High.Extended.Orders 21 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c212_0_ok
  · exact root_reject h hm c212_1_ok
  · exact root_reject h hm c212_2_ok
  · exact root_reject h hm c212_3_ok
  · exact root_reject h hm c212_4_ok
  · exact root_reject h hm c212_5_ok
  · exact root_reject h hm c212_6_ok

private def c213_0 : Tree :=
  (.leaf ⟨1,4,0,[-168,-138,-98,-43,13,-10,1,116],[(0,98),(1,71),(2,52),(3,7),(4,71),(5,68),(6,48),(7,30),(8,71),(9,174),(10,218),(11,147)]⟩)

private theorem c213_0_ok : check 21 3 ⟨5,6,6,7⟩ [] [] c213_0 = true := by
  decide +kernel

private def c213_1 : Tree :=
  (.leaf ⟨1,4,0,[-140,-113,-81,-42,10,-8,1,101],[(0,73),(1,56),(2,39),(3,1),(4,57),(5,56),(6,40),(7,22),(8,57),(9,145),(10,169),(11,120)]⟩)

private theorem c213_1_ok : check 21 3 ⟨5,7,5,7⟩ [] [] c213_1 = true := by
  decide +kernel

private def c213_2 : Tree :=
  (.leaf ⟨1,6,0,[-209,-170,-110,-61,10,-10,1,163],[(0,110),(1,78),(2,54),(4,81),(5,81),(6,57),(7,34),(8,88),(9,203),(10,263),(11,171)]⟩)

private theorem c213_2_ok : check 21 3 ⟨6,6,6,6⟩ [] [] c213_2 = true := by
  decide +kernel

private def c213_3 : Tree :=
  (.leaf ⟨1,5,0,[-167,-135,-93,-51,10,-9,1,125],[(0,85),(1,64),(2,45),(4,65),(5,66),(6,46),(7,25),(8,70),(9,169),(10,200),(11,140)]⟩)

private theorem c213_3_ok : check 21 3 ⟨6,7,5,6⟩ [] [] c213_3 = true := by
  decide +kernel

private def c213_4 : Tree :=
  (.leaf ⟨1,3,0,[-143,-122,-87,-37,11,-9,1,92],[(0,86),(1,66),(2,47),(3,10),(4,64),(5,63),(6,46),(7,27),(8,69),(9,161),(10,174),(11,135)]⟩)

private theorem c213_4_ok : check 21 3 ⟨6,8,4,7⟩ [] [] c213_4 = true := by
  decide +kernel

private def c213_5 : Tree :=
  (.leaf ⟨1,4,0,[-145,-116,-81,-43,8,-7,1,100],[(0,81),(1,55),(2,39),(3,3),(4,63),(5,55),(6,40),(7,24),(8,63),(9,141),(10,215),(11,118)]⟩)

private theorem c213_5_ok : check 21 3 ⟨7,4,9,4⟩ [] [] c213_5 = true := by
  decide +kernel

private def c213_6 : Tree :=
  (.leaf ⟨1,4,0,[-126,-100,-67,-38,8,-7,1,95],[(0,67),(1,44),(2,33),(4,50),(5,44),(6,31),(7,19),(8,52),(9,111),(10,189),(11,91)]⟩)

private theorem c213_6_ok : check 21 3 ⟨8,4,9,3⟩ [] [] c213_6 = true := by
  decide +kernel

theorem reject21_3 {μ : GridPt → ℕ} (h : Frame 21 3 μ)
    (hm : High.Extended.Orders 21 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c213_0_ok
  · exact root_reject h hm c213_1_ok
  · exact root_reject h hm c213_2_ok
  · exact root_reject h hm c213_3_ok
  · exact root_reject h hm c213_4_ok
  · exact root_reject h hm c213_5_ok
  · exact root_reject h hm c213_6_ok

end Erdos699.Peaks.Eight.Quint.Geo.Third
