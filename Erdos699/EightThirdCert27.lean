module

public import Erdos699.EightThirdCheck

/-! # The two positions of a missing third-row mark in degree 27 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private def c272_0 : Tree :=
  (.leaf ⟨1,2,0,[-92,-63,-47,-31,4,-3,0,57],[(0,47),(1,32),(2,12),(3,12),(4,47),(5,24),(6,22),(7,13),(8,32),(9,90),(10,126),(11,71)]⟩)

private theorem c272_0_ok : check 27 2 ⟨5,8,8,9⟩ [] [] c272_0 = true := by
  decide +kernel

private def c272_1 : Tree :=
  (.leaf ⟨1,2,0,[-74,-53,-34,-28,-1,0,0,54],[(0,34),(1,24),(2,7),(3,8),(4,34),(5,16),(6,16),(7,8),(8,24),(9,69),(10,96),(11,54)]⟩)

private theorem c272_1_ok : check 27 2 ⟨6,8,7,9⟩ [] [] c272_1 = true := by
  decide +kernel

private def c272_2 : Tree :=
  (.leaf ⟨1,3,0,[-99,-69,-43,-36,-1,0,0,84],[(0,43),(1,28),(2,3),(3,9),(4,42),(5,16),(6,19),(7,8),(8,28),(9,88),(10,127),(11,62)]⟩)

private theorem c272_2_ok : check 27 2 ⟨7,8,7,8⟩ [] [] c272_2 = true := by
  decide +kernel

private def c272_3 : Tree :=
  (.leaf ⟨1,1,0,[-33,-23,-14,-12,0,0,0,28],[(0,14),(1,9),(2,1),(3,3),(4,14),(5,5),(6,6),(7,3),(8,9),(9,29),(10,44),(11,21)]⟩)

private theorem c272_3_ok : check 27 2 ⟨7,8,8,7⟩ [] [] c272_3 = true := by
  decide +kernel

private def c272_4 : Tree :=
  (.test (true,0)
    (.test (false,0)
      (.test (false,1)
        (.test (false,3)
          (.leaf ⟨1,16,0,[-503,-353,-214,-195,-13,5,-1,434,0,0,0,0,0,-4],[(0,233),(1,85),(2,8),(3,60),(4,214),(5,79),(6,102),(7,39),(8,143),(9,432),(10,607),(11,318)]⟩)
          (.test (false,2)
            (.leaf ⟨1,120,0,[-4007,-2803,-1801,-1438,-58,7,-6,3348,0,0,0,0,8],[(0,1753),(1,1222),(2,139),(4,1697),(5,662),(6,762),(7,311),(8,1142),(9,3623),(10,4650),(11,2573),(12,380)]⟩)
            (.leaf ⟨1,8,0,[-290,-209,-129,-116,-10,4,-1,209],[(0,129),(1,95),(4,129),(5,63),(6,62),(7,33),(8,95),(9,272),(10,337),(11,207),(12,30),(13,33)]⟩)))
        (.leaf ⟨1,8,0,[-289,-208,-128,-117,-11,5,-1,207],[(0,128),(2,30),(3,31),(4,128),(5,63),(6,62),(7,33),(8,95),(9,271),(10,336),(11,206),(12,95)]⟩))
      (.leaf ⟨1,2,0,[-73,-51,-33,-26,0,0,0,56],[(1,23),(2,5),(3,8),(4,33),(5,15),(6,15),(7,8),(8,23),(9,68),(10,86),(11,50),(12,33)]⟩))
    (.leaf ⟨1,1,0,[-37,-27,-17,-14,0,0,0,28],[(0,17),(1,12),(2,3),(3,4),(5,8),(6,8),(7,4),(8,12),(9,35),(10,46),(11,26),(12,17)]⟩))

private theorem c272_4_ok : check 27 2 ⟨7,9,6,8⟩ [] [] c272_4 = true := by
  decide +kernel

private def c272_5 : Tree :=
  (.leaf ⟨1,1,0,[-47,-33,-23,-18,0,0,0,26],[(0,23),(1,18),(2,8),(3,7),(4,23),(5,14),(6,12),(7,7),(8,20),(9,47),(10,56),(11,38)]⟩)

private theorem c272_5_ok : check 27 2 ⟨8,10,5,9⟩ [] [] c272_5 = true := by
  decide +kernel

private def c272_6 : Tree :=
  (.leaf ⟨1,1,0,[-33,-22,-14,-12,0,0,0,30],[(0,14),(1,8),(3,3),(4,15),(5,4),(6,6),(7,3),(8,10),(9,24),(10,50),(11,17)]⟩)

private theorem c272_6_ok : check 27 2 ⟨9,5,11,5⟩ [] [] c272_6 = true := by
  decide +kernel

private def c272_7 : Tree :=
  (.leaf ⟨1,8,0,[-280,-202,-122,-110,-8,3,-1,219],[(0,122),(1,82),(2,21),(3,28),(4,124),(5,52),(6,60),(7,29),(8,98),(9,239),(10,375),(11,183)]⟩)

private theorem c272_7_ok : check 27 2 ⟨9,7,8,7⟩ [] [] c272_7 = true := by
  decide +kernel

private def c272_8 : Tree :=
  (.leaf ⟨1,1,0,[-39,-28,-18,-13,0,0,0,31],[(0,20),(1,12),(2,2),(3,5),(4,19),(5,8),(6,9),(7,5),(8,14),(9,33),(10,63),(11,23)]⟩)

private theorem c272_8_ok : check 27 2 ⟨10,5,12,4⟩ [] [] c272_8 = true := by
  decide +kernel

theorem reject27_2 {μ : GridPt → ℕ} (h : Frame 27 2 μ)
    (hm : High.Extended.Orders 27 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c272_0_ok
  · exact root_reject h hm c272_1_ok
  · exact root_reject h hm c272_2_ok
  · exact root_reject h hm c272_3_ok
  · exact root_reject h hm c272_4_ok
  · exact root_reject h hm c272_5_ok
  · exact root_reject h hm c272_6_ok
  · exact root_reject h hm c272_7_ok
  · exact root_reject h hm c272_8_ok

private def c273_0 : Tree :=
  (.leaf ⟨1,1,0,[-52,-42,-29,-16,2,-2,0,36],[(0,28),(1,21),(2,16),(3,1),(4,22),(5,21),(6,15),(7,9),(8,22),(9,53),(10,66),(11,46)]⟩)

private theorem c273_0_ok : check 27 3 ⟨5,8,8,9⟩ [] [] c273_0 = true := by
  decide +kernel

private def c273_1 : Tree :=
  (.leaf ⟨1,3,0,[-135,-108,-78,-35,11,-9,1,103],[(0,72),(1,51),(2,37),(4,52),(5,50),(6,35),(7,21),(8,52),(9,134),(10,166),(11,113)]⟩)

private theorem c273_1_ok : check 27 3 ⟨6,8,7,9⟩ [] [] c273_1 = true := by
  decide +kernel

private def c273_2 : Tree :=
  (.leaf ⟨1,4,0,[-171,-135,-94,-51,11,-10,1,131],[(0,87),(1,61),(2,43),(4,65),(5,63),(6,45),(7,27),(8,69),(9,167),(10,209),(11,140)]⟩)

private theorem c273_2_ok : check 27 3 ⟨7,8,7,8⟩ [] [] c273_2 = true := by
  decide +kernel

private def c273_3 : Tree :=
  (.leaf ⟨1,4,0,[-172,-136,-95,-50,12,-10,1,131],[(0,88),(1,61),(2,44),(4,67),(5,64),(6,45),(7,27),(8,69),(9,168),(10,219),(11,141)]⟩)

private theorem c273_3_ok : check 27 3 ⟨7,8,8,7⟩ [] [] c273_3 = true := by
  decide +kernel

private def c273_4 : Tree :=
  (.leaf ⟨1,5,0,[-205,-165,-113,-66,11,-10,1,159],[(0,103),(1,75),(2,53),(4,75),(5,78),(6,55),(7,32),(8,85),(9,201),(10,238),(11,168)]⟩)

private theorem c273_4_ok : check 27 3 ⟨7,9,6,8⟩ [] [] c273_4 = true := by
  decide +kernel

private def c273_5 : Tree :=
  (.leaf ⟨1,3,0,[-165,-135,-99,-46,13,-10,1,109],[(0,93),(1,72),(2,51),(3,8),(4,72),(5,68),(6,51),(7,30),(8,78),(9,179),(10,195),(11,150)]⟩)

private theorem c273_5_ok : check 27 3 ⟨8,10,5,9⟩ [] [] c273_5 = true := by
  decide +kernel

private def c273_6 : Tree :=
  (.leaf ⟨1,4,0,[-158,-126,-85,-48,8,-7,1,120],[(0,78),(1,54),(2,38),(4,62),(5,54),(6,38),(7,24),(8,62),(9,140),(10,228),(11,116)]⟩)

private theorem c273_6_ok : check 27 3 ⟨9,5,11,5⟩ [] [] c273_6 = true := by
  decide +kernel

private def c273_7 : Tree :=
  (.leaf ⟨1,4,0,[-170,-134,-94,-51,12,-10,1,130],[(0,86),(1,61),(2,43),(4,66),(5,63),(6,45),(7,28),(8,71),(9,159),(10,217),(11,139)]⟩)

private theorem c273_7_ok : check 27 3 ⟨9,7,8,7⟩ [] [] c273_7 = true := by
  decide +kernel

private def c273_8 : Tree :=
  (.leaf ⟨1,1,0,[-43,-35,-23,-13,2,-2,0,32],[(0,23),(1,15),(2,11),(4,18),(5,16),(6,11),(7,7),(8,19),(9,39),(10,65),(11,33)]⟩)

private theorem c273_8_ok : check 27 3 ⟨10,5,12,4⟩ [] [] c273_8 = true := by
  decide +kernel

theorem reject27_3 {μ : GridPt → ℕ} (h : Frame 27 3 μ)
    (hm : High.Extended.Orders 27 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c273_0_ok
  · exact root_reject h hm c273_1_ok
  · exact root_reject h hm c273_2_ok
  · exact root_reject h hm c273_3_ok
  · exact root_reject h hm c273_4_ok
  · exact root_reject h hm c273_5_ok
  · exact root_reject h hm c273_6_ok
  · exact root_reject h hm c273_7_ok
  · exact root_reject h hm c273_8_ok

end Erdos699.Peaks.Eight.Quint.Geo.Third
