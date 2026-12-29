module

public import Erdos699.EightThirdCheck

/-! # The two positions of a missing third-row mark in degree 23 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

private def c232_0 : Tree :=
  (.leaf ⟨1,3,0,[-107,-78,-54,-38,3,-2,0,67],[(0,54),(1,40),(2,14),(3,13),(4,55),(5,29),(6,27),(7,13),(8,40),(9,107),(10,145),(11,87)]⟩)

private theorem c232_0_ok : check 23 2 ⟨5,7,6,8⟩ [] [] c232_0 = true := by
  decide +kernel

private def c232_1 : Tree :=
  (.leaf ⟨1,1,0,[-33,-23,-15,-13,0,0,0,23],[(0,15),(1,11),(2,3),(3,4),(4,16),(5,8),(6,7),(7,4),(8,11),(9,31),(10,43),(11,25)]⟩)

private theorem c232_1_ok : check 23 2 ⟨6,7,6,7⟩ [] [] c232_1 = true := by
  decide +kernel

private def c232_2 : Tree :=
  (.leaf ⟨1,1,0,[-37,-26,-18,-13,1,-1,0,24],[(0,18),(1,13),(2,4),(3,5),(4,18),(5,9),(6,9),(7,5),(8,13),(9,35),(10,50),(11,27)]⟩)

private theorem c232_2_ok : check 23 2 ⟨6,7,7,6⟩ [] [] c232_2 = true := by
  decide +kernel

private def c232_3 : Tree :=
  (.test (false,0)
    (.test (true,0)
      (.test (false,1)
        (.test (false,3)
          (.leaf ⟨1,16,0,[-482,-328,-217,-181,-9,4,-1,363,0,0,0,0,0,-3],[(0,225),(1,104),(2,36),(3,68),(4,211),(5,92),(6,99),(7,51),(8,151),(9,439),(10,596),(11,311)]⟩)
          (.leaf ⟨1,8,0,[-273,-192,-128,-112,-1,0,0,178],[(0,128),(1,96),(2,33),(4,131),(5,66),(6,66),(7,33),(8,98),(9,259),(10,322),(11,196),(12,36)]⟩))
        (.leaf ⟨1,1,0,[-35,-24,-16,-14,0,0,0,22],[(0,16),(2,4),(3,4),(4,16),(5,9),(6,8),(7,4),(8,13),(9,33),(10,41),(11,27),(12,13)]⟩))
      (.leaf ⟨1,6,0,[-230,-162,-114,-83,8,-6,1,138],[(0,114),(1,83),(2,31),(3,32),(5,64),(6,58),(7,32),(8,88),(9,237),(10,282),(11,176),(12,121)]⟩))
    (.leaf ⟨1,2,0,[-72,-55,-36,-26,1,-1,0,45],[(1,27),(2,11),(3,10),(4,35),(5,20),(6,18),(7,10),(8,28),(9,75),(10,94),(11,57),(12,39)]⟩))

private theorem c232_3_ok : check 23 2 ⟨6,8,5,7⟩ [] [] c232_3 = true := by
  decide +kernel

private def c232_4 : Tree :=
  (.test (true,0)
    (.test (false,0)
      (.test (false,1)
        (.test (false,3)
          (.test (false,2)
            (.leaf ⟨1,2,0,[-82,-55,-34,-31,-1,0,0,73,29,0,0,0,0,7,-5],[(0,48),(1,28),(3,37),(4,40),(5,18),(6,22),(7,14),(8,30),(9,80),(10,100),(11,50)]⟩)
            (.leaf ⟨1,6,0,[-208,-153,-99,-87,-2,0,0,127,0,0,0,0,0,-1],[(0,102),(1,64),(3,35),(4,101),(5,56),(6,53),(7,28),(8,83),(9,204),(10,251),(11,163),(12,31)]⟩))
          (.leaf ⟨1,20,0,[-756,-529,-369,-302,9,-8,1,422],[(0,369),(1,282),(2,118),(4,371),(5,228),(6,199),(7,119),(8,317),(9,757),(10,900),(11,609),(12,118)]⟩))
        (.leaf ⟨1,8,0,[-329,-229,-165,-121,8,-6,1,179],[(0,165),(2,57),(3,52),(4,166),(5,98),(6,90),(7,53),(8,142),(9,327),(10,394),(11,271),(12,126)]⟩))
      (.leaf ⟨1,8,0,[-326,-230,-165,-121,8,-6,1,175],[(1,126),(2,58),(3,52),(4,166),(5,98),(6,90),(7,52),(8,142),(9,340),(10,380),(11,272),(12,166)]⟩))
    (.leaf ⟨1,8,0,[-329,-229,-165,-121,9,-6,1,178],[(0,165),(1,126),(2,57),(3,52),(5,97),(6,90),(7,52),(8,142),(9,340),(10,395),(11,271),(12,167)]⟩))

private theorem c232_4_ok : check 23 2 ⟨7,8,4,8⟩ [] [] c232_4 = true := by
  decide +kernel

private def c232_5 : Tree :=
  (.leaf ⟨1,1,0,[-31,-21,-15,-10,1,-1,0,24],[(0,15),(1,9),(2,2),(3,4),(4,15),(5,6),(6,7),(7,4),(8,11),(9,25),(10,50),(11,19)]⟩)

private theorem c232_5_ok : check 23 2 ⟨8,4,10,4⟩ [] [] c232_5 = true := by
  decide +kernel

private def c232_6 : Tree :=
  (.leaf ⟨1,2,0,[-73,-52,-36,-28,1,-1,0,44],[(0,36),(1,25),(2,11),(3,11),(4,36),(5,19),(6,19),(7,11),(8,29),(9,68),(10,101),(11,55)]⟩)

private theorem c232_6_ok : check 23 2 ⟨8,6,7,6⟩ [] [] c232_6 = true := by
  decide +kernel

theorem reject23_2 {μ : GridPt → ℕ} (h : Frame 23 2 μ)
    (hm : High.Extended.Orders 23 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c232_0_ok
  · exact root_reject h hm c232_1_ok
  · exact root_reject h hm c232_2_ok
  · exact root_reject h hm c232_3_ok
  · exact root_reject h hm c232_4_ok
  · exact root_reject h hm c232_5_ok
  · exact root_reject h hm c232_6_ok

private def c233_0 : Tree :=
  (.leaf ⟨1,4,0,[-180,-151,-103,-49,11,-10,1,124],[(0,103),(1,78),(2,55),(3,7),(4,78),(5,71),(6,54),(7,34),(8,78),(9,188),(10,229),(11,165)]⟩)

private theorem c233_0_ok : check 23 3 ⟨5,7,6,8⟩ [] [] c233_0 = true := by
  decide +kernel

private def c233_1 : Tree :=
  (.leaf ⟨1,6,0,[-233,-193,-124,-75,8,-8,1,171],[(0,121),(1,94),(2,66),(4,96),(5,93),(6,65),(7,40),(8,96),(9,238),(10,289),(11,198)]⟩)

private theorem c233_1_ok : check 23 3 ⟨6,7,6,7⟩ [] [] c233_1 = true := by
  decide +kernel

private def c233_2 : Tree :=
  (.leaf ⟨1,5,0,[-197,-161,-105,-62,8,-8,1,144],[(0,105),(1,79),(2,55),(4,81),(5,77),(6,56),(7,33),(8,86),(9,200),(10,257),(11,166)]⟩)

private theorem c233_2_ok : check 23 3 ⟨6,7,7,6⟩ [] [] c233_2 = true := by
  decide +kernel

private def c233_3 : Tree :=
  (.leaf ⟨1,8,0,[-309,-257,-164,-100,10,-11,1,231],[(0,161),(1,124),(2,87),(4,126),(5,124),(6,87),(7,52),(8,135),(9,317),(10,366),(11,264)]⟩)

private theorem c233_3_ok : check 23 3 ⟨6,8,5,7⟩ [] [] c233_3 = true := by
  decide +kernel

private def c233_4 : Tree :=
  (.leaf ⟨1,5,0,[-201,-165,-111,-57,11,-10,1,151],[(0,105),(1,80),(2,55),(3,1),(4,80),(5,80),(6,59),(7,36),(8,90),(9,205),(10,225),(11,175)]⟩)

private theorem c233_4_ok : check 23 3 ⟨7,8,4,8⟩ [] [] c233_4 = true := by
  decide +kernel

private def c233_5 : Tree :=
  (.leaf ⟨1,1,0,[-35,-29,-19,-11,1,-1,0,27],[(0,19),(1,12),(2,9),(4,14),(5,13),(6,9),(7,5),(8,15),(9,32),(10,53),(11,27)]⟩)

private theorem c233_5_ok : check 23 3 ⟨8,4,10,4⟩ [] [] c233_5 = true := by
  decide +kernel

private def c233_6 : Tree :=
  (.leaf ⟨1,1,0,[-40,-33,-21,-13,1,-1,0,29],[(0,21),(1,16),(2,11),(4,16),(5,16),(6,11),(7,7),(8,18),(9,40),(10,51),(11,34)]⟩)

private theorem c233_6_ok : check 23 3 ⟨8,6,7,6⟩ [] [] c233_6 = true := by
  decide +kernel

theorem reject23_3 {μ : GridPt → ℕ} (h : Frame 23 3 μ)
    (hm : High.Extended.Orders 23 (orders μ)) : False := by
  simp only [High.Extended.Orders] at hm
  rcases hm with hm|hm|hm|hm|hm|hm|hm
  · exact root_reject h hm c233_0_ok
  · exact root_reject h hm c233_1_ok
  · exact root_reject h hm c233_2_ok
  · exact root_reject h hm c233_3_ok
  · exact root_reject h hm c233_4_ok
  · exact root_reject h hm c233_5_ok
  · exact root_reject h hm c233_6_ok

end Erdos699.Peaks.Eight.Quint.Geo.Third
