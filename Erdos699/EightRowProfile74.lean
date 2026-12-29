module

public import Erdos699.EightRowProfile

/-! # Row counts 1 2 1 4 5 2 7 4 exclude all possible orders of a small factor -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.RowProfile
open Cut.Active
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000

def shape74 : List ℕ := [1,2,1,4,5,2,7,4]

private theorem c21_0 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨5,6,6,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-95,-81,-33,-91,-22,13,-2],[(0,33),(1,24),(2,15),(3,9),(4,33),(5,24),(6,15),(7,9),(8,48),(9,81),(10,126),(11,120)],[(1,36),(2,252),(3,143),(4,76),(5,36),(7,171)]⟩)) (by decide +kernel)

private theorem c21_1 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨5,7,5,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-111,-95,-39,-107,-26,15,-2],[(0,39),(1,28),(2,17),(3,11),(4,39),(5,28),(6,17),(7,11),(8,56),(9,109),(10,134),(11,140)],[(0,140),(1,84),(2,294),(3,167),(4,88),(5,42),(7,199)]⟩)) (by decide +kernel)

private theorem c21_2 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨6,6,6,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨18,[-259,-219,-111,-251,-50,29,-4],[(0,75),(1,54),(2,33),(3,21),(4,75),(5,54),(6,33),(7,21),(8,126),(9,201),(10,330),(11,288)],[(1,108),(2,540),(3,457),(4,260),(5,108),(6,36),(7,519)]⟩)) (by decide +kernel)

private theorem c21_3 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨6,7,5,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨60,[-835,-715,-355,-835,-166,97,-14],[(0,235),(1,166),(2,97),(3,69),(4,235),(5,166),(6,97),(7,69),(8,406),(9,762),(10,951),(11,932)],[(0,1200),(1,720),(2,1800),(3,1454),(4,868),(5,360),(6,120),(7,1800)]⟩)) (by decide +kernel)

private theorem c21_4 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨6,8,4,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-97,-82,-34,-91,-22,13,-2],[(0,34),(1,25),(2,16),(3,9),(4,34),(5,25),(6,16),(7,9),(8,49),(9,95),(10,104),(11,122)],[(0,72),(1,72),(2,252),(3,148),(4,72),(5,36),(7,166)]⟩)) (by decide +kernel)

private theorem c21_5 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨7,4,9,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-51,-48,-24,-53,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,32),(10,96),(11,40)],[(1,8),(2,48),(3,80),(4,80),(5,48),(6,8),(7,120)]⟩)) (by decide +kernel)

private theorem c21_6 {μ : GridPt → ℕ} (h : Frame shape74 21 μ)
    (hm : Nine.Quad.LE ⟨8,4,9,3⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-51,-48,-24,-53,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,32),(10,96),(11,32)],[(1,8),(2,14),(3,80),(4,80),(5,48),(6,8),(7,120)]⟩)) (by decide +kernel)

private theorem c22_0 {μ : GridPt → ℕ} (h : Frame shape74 22 μ)
    (hm : Nine.Quad.LE ⟨5,7,6,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨8,[-115,-108,-49,-111,-22,13,-2],[(0,33),(1,24),(2,15),(3,9),(4,33),(5,24),(6,15),(7,9),(8,56),(9,105),(10,146),(11,144)],[(0,240),(1,96),(2,336),(3,203),(4,160),(5,48),(6,16),(7,231)]⟩)) (by decide +kernel)

private theorem c22_1 {μ : GridPt → ℕ} (h : Frame shape74 22 μ)
    (hm : Nine.Quad.LE ⟨6,7,5,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨21,[-283,-246,-120,-288,-58,34,-5],[(0,78),(1,53),(2,29),(3,19),(4,78),(5,53),(6,29),(7,19),(8,132),(9,257),(10,323),(11,359)],[(0,420),(1,252),(2,882),(3,509),(4,323),(5,126),(6,42),(7,630)]⟩)) (by decide +kernel)

private theorem c22_2 {μ : GridPt → ℕ} (h : Frame shape74 22 μ)
    (hm : Nine.Quad.LE ⟨6,7,6,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨21,[-283,-246,-120,-288,-58,34,-5],[(0,78),(1,53),(2,29),(3,19),(4,78),(5,53),(6,29),(7,19),(8,132),(9,257),(10,365),(11,317)],[(0,630),(1,252),(2,630),(3,509),(4,323),(5,126),(6,42),(7,630)]⟩)) (by decide +kernel)

private theorem c22_3 {μ : GridPt → ℕ} (h : Frame shape74 22 μ)
    (hm : Nine.Quad.LE ⟨6,8,4,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨48,[-646,-561,-273,-657,-133,78,-11],[(0,177),(1,122),(2,66),(3,44),(4,177),(5,122),(6,66),(7,44),(8,303),(9,587),(10,642),(11,820)],[(0,576),(1,576),(2,2016),(3,1163),(4,738),(5,288),(6,96),(7,1440)]⟩)) (by decide +kernel)

private theorem c22_4 {μ : GridPt → ℕ} (h : Frame shape74 22 μ)
    (hm : Nine.Quad.LE ⟨7,5,9,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-51,-48,-24,-53,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,40),(10,96),(11,40)],[(1,24),(2,48),(3,80),(4,80),(5,48),(6,8),(7,120)]⟩)) (by decide +kernel)

private theorem c22_5 {μ : GridPt → ℕ} (h : Frame shape74 22 μ)
    (hm : Nine.Quad.LE ⟨8,4,9,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-51,-48,-24,-53,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,32),(10,96),(11,40)],[(1,8),(2,34),(3,80),(4,80),(5,48),(6,8),(7,120)]⟩)) (by decide +kernel)

private theorem c23_0 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨5,7,6,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨5,[-77,-68,-31,-71,-14,8,-1],[(0,21),(1,15),(2,9),(3,6),(4,21),(5,15),(6,9),(7,6),(8,35),(9,66),(10,92),(11,100)],[(1,60),(2,280),(3,150),(4,100),(5,30),(6,10),(7,150)]⟩)) (by decide +kernel)

private theorem c23_1 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨6,7,6,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨9,[-138,-122,-55,-127,-25,15,-2],[(0,37),(1,27),(2,17),(3,10),(4,37),(5,27),(6,17),(7,10),(8,63),(9,118),(10,165),(11,162)],[(0,270),(1,108),(2,378),(3,270),(4,180),(5,54),(6,18),(7,270)]⟩)) (by decide +kernel)

private theorem c23_2 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨6,7,7,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨9,[-132,-114,-51,-123,-25,15,-2],[(0,33),(1,21),(2,12),(3,8),(4,33),(5,21),(6,12),(7,8),(8,57),(9,108),(10,174),(11,132)],[(1,108),(2,270),(3,270),(4,180),(5,54),(6,18),(7,270)]⟩)) (by decide +kernel)

private theorem c23_3 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨6,8,5,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨18,[-276,-244,-111,-255,-50,29,-4],[(0,75),(1,54),(2,33),(3,21),(4,75),(5,54),(6,33),(7,21),(8,126),(9,237),(10,294),(11,324)],[(0,360),(1,216),(2,756),(3,540),(4,360),(5,108),(6,36),(7,540)]⟩)) (by decide +kernel)

private theorem c23_4 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨7,8,4,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨5,[-77,-68,-31,-71,-14,8,-1],[(0,21),(1,15),(2,9),(3,6),(4,21),(5,15),(6,9),(7,6),(8,45),(9,66),(10,72),(11,100)],[(1,60),(2,280),(3,150),(4,100),(5,60),(6,10),(7,150)]⟩)) (by decide +kernel)

private theorem c23_5 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨8,4,10,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-59,-48,-24,-53,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,32),(10,104),(11,40)],[(1,8),(2,48),(3,120),(4,80),(5,48),(6,8),(7,120)]⟩)) (by decide +kernel)

private theorem c23_6 {μ : GridPt → ℕ} (h : Frame shape74 23 μ)
    (hm : Nine.Quad.LE ⟨8,6,7,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨5,[-77,-68,-31,-71,-14,8,-1],[(0,21),(1,15),(2,9),(3,6),(4,21),(5,15),(6,9),(7,6),(8,45),(9,56),(10,102),(11,80)],[(1,30),(2,150),(3,150),(4,100),(5,60),(6,10),(7,150)]⟩)) (by decide +kernel)

private theorem c24_0 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨5,7,7,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-107,-97,-42,-97,-25,15,-2],[(0,37),(1,27),(2,16),(3,10),(4,37),(5,27),(6,16),(7,10),(8,50),(9,100),(10,147),(11,138)],[(1,72),(2,336),(3,180),(4,120),(5,36),(6,4),(7,180)]⟩)) (by decide +kernel)

private theorem c24_1 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨6,7,7,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨8,[-127,-113,-52,-116,-26,15,-2],[(0,36),(1,26),(2,15),(3,11),(4,36),(5,26),(6,15),(7,11),(8,58),(9,110),(10,169),(11,147)],[(0,336),(1,96),(2,336),(3,240),(4,160),(5,48),(6,16),(7,240)]⟩)) (by decide +kernel)

private theorem c24_2 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨6,8,6,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-177,-158,-75,-163,-35,21,-3],[(0,53),(1,38),(2,23),(3,15),(4,53),(5,38),(6,23),(7,15),(8,82),(9,157),(10,216),(11,208)],[(0,330),(1,132),(2,462),(3,330),(4,220),(5,66),(6,22),(7,330)]⟩)) (by decide +kernel)

private theorem c24_3 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨7,9,4,9⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨3,[-59,-53,-23,-53,-12,7,-1],[(0,23),(1,18),(2,13),(3,5),(4,23),(5,18),(6,13),(7,5),(8,36),(9,65),(10,64),(11,84)],[(1,60),(2,216),(3,90),(4,40),(5,36),(7,90)]⟩)) (by decide +kernel)

private theorem c24_4 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨8,5,9,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨5,[-91,-82,-32,-82,-23,13,-2],[(0,32),(1,22),(2,13),(3,8),(4,32),(5,22),(6,13),(7,8),(8,52),(9,74),(10,145),(11,93)],[(1,30),(2,150),(3,150),(4,100),(5,60),(7,150)]⟩)) (by decide +kernel)

private theorem c24_5 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨8,5,10,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-59,-48,-24,-53,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,40),(10,104),(11,40)],[(1,24),(2,34),(3,120),(4,80),(5,48),(6,8),(7,120)]⟩)) (by decide +kernel)

private theorem c24_6 {μ : GridPt → ℕ} (h : Frame shape74 24 μ)
    (hm : Nine.Quad.LE ⟨8,6,8,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-111,-99,-46,-102,-22,13,-2],[(0,32),(1,22),(2,13),(3,9),(4,32),(5,22),(6,13),(7,9),(8,64),(9,82),(10,161),(11,115)],[(1,42),(2,210),(3,210),(4,140),(5,84),(6,14),(7,210)]⟩)) (by decide +kernel)

private theorem c25_0 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨5,8,7,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-111,-97,-42,-107,-25,15,-2],[(0,37),(1,27),(2,16),(3,10),(4,37),(5,27),(6,16),(7,10),(8,50),(9,100),(10,147),(11,138)],[(0,252),(1,72),(2,336),(3,201),(4,120),(5,36),(6,4),(7,239)]⟩)) (by decide +kernel)

private theorem c25_1 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨6,7,7,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-116,-99,-46,-116,-22,13,-2],[(0,32),(1,22),(2,13),(3,9),(4,32),(5,22),(6,13),(7,9),(8,50),(9,96),(10,147),(11,143)],[(0,294),(1,84),(2,392),(3,238),(4,140),(5,42),(6,14),(7,294)]⟩)) (by decide +kernel)

private theorem c25_2 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨6,8,6,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-182,-155,-72,-182,-35,21,-3],[(0,50),(1,35),(2,21),(3,15),(4,50),(5,35),(6,21),(7,15),(8,79),(9,151),(10,210),(11,224)],[(1,132),(2,616),(3,374),(4,220),(5,66),(6,22),(7,462)]⟩)) (by decide +kernel)

private theorem c25_3 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨7,7,7,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-182,-155,-72,-182,-35,21,-3],[(0,50),(1,35),(2,21),(3,15),(4,50),(5,35),(6,21),(7,15),(8,101),(9,151),(10,232),(11,202)],[(1,132),(2,462),(3,374),(4,220),(5,132),(6,22),(7,462)]⟩)) (by decide +kernel)

private theorem c25_4 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨7,9,5,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-125,-106,-50,-116,-22,13,-2],[(0,36),(1,27),(2,18),(3,9),(4,36),(5,27),(6,18),(7,9),(8,69),(9,119),(10,129),(11,152)],[(0,140),(1,140),(2,392),(3,266),(4,140),(5,84),(6,14),(7,266)]⟩)) (by decide +kernel)

private theorem c25_5 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨8,5,10,5⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-62,-52,-24,-64,-12,7,-1],[(0,16),(1,10),(2,6),(3,4),(4,16),(5,10),(6,6),(7,4),(8,34),(9,42),(10,104),(11,52)],[(1,24),(2,80),(3,132),(4,80),(5,48),(6,8),(7,168)]⟩)) (by decide +kernel)

private theorem c25_6 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨8,5,11,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨5,[-75,-62,-32,-73,-10,6,-1],[(0,22),(1,8),(2,5),(3,3),(4,22),(5,8),(6,5),(7,3),(8,38),(9,50),(10,143),(11,47)],[(1,30),(2,30),(3,150),(4,100),(5,60),(6,10),(7,210)]⟩)) (by decide +kernel)

private theorem c25_7 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨8,6,8,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-116,-99,-46,-116,-22,13,-2],[(0,32),(1,22),(2,13),(3,9),(4,32),(5,22),(6,13),(7,9),(8,64),(9,82),(10,161),(11,129)],[(1,42),(2,294),(3,238),(4,140),(5,84),(6,14),(7,294)]⟩)) (by decide +kernel)

private theorem c25_8 {μ : GridPt → ℕ} (h : Frame shape74 25 μ)
    (hm : Nine.Quad.LE ⟨8,9,4,9⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-77,-63,-31,-66,-13,7,-1],[(0,23),(1,18),(2,13),(3,5),(4,23),(5,18),(6,13),(7,5),(8,42),(9,74),(10,71),(11,100)],[(0,48),(1,80),(2,288),(3,168),(4,69),(5,48),(6,8),(7,136)]⟩)) (by decide +kernel)

private theorem c26_0 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨6,8,7,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-100,-90,-42,-102,-22,13,-2],[(0,30),(1,20),(2,11),(3,7),(4,30),(5,20),(6,11),(7,7),(8,42),(9,86),(10,131),(11,125)],[(1,72),(2,336),(3,197),(4,134),(5,36),(6,12),(7,252)]⟩)) (by decide +kernel)

private theorem c26_1 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨7,8,7,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-153,-145,-57,-167,-35,21,-3],[(0,35),(1,21),(2,6),(4,35),(5,21),(6,6),(8,72),(9,122),(10,202),(11,173)],[(0,462),(1,132),(2,462),(3,374),(4,315),(5,132),(6,22),(7,462)]⟩)) (by decide +kernel)

private theorem c26_2 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨7,9,6,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-72,-62,-30,-68,-14,8,-1],[(0,22),(1,16),(2,10),(3,6),(4,22),(5,16),(6,10),(7,6),(8,40),(9,71),(10,85),(11,89)],[(1,80),(2,224),(3,144),(4,80),(5,48),(6,8),(7,156)]⟩)) (by decide +kernel)

private theorem c26_3 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨8,7,8,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-107,-93,-45,-103,-22,13,-2],[(0,33),(1,24),(2,15),(3,9),(4,33),(5,24),(6,15),(7,9),(8,60),(9,93),(10,150),(11,120)],[(0,336),(1,72),(2,252),(3,208),(4,125),(5,72),(6,12),(7,241)]⟩)) (by decide +kernel)

private theorem c26_4 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨9,5,10,6⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨4,[-65,-60,-28,-68,-15,9,-1],[(0,20),(1,12),(2,7),(3,5),(4,20),(5,12),(6,7),(7,5),(8,44),(9,48),(10,111),(11,65)],[(1,24),(2,120),(3,124),(4,95),(5,80),(6,8),(7,168)]⟩)) (by decide +kernel)

private theorem c26_5 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨9,5,11,5⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨3,[-49,-45,-21,-51,-11,6,-1],[(0,15),(1,9),(2,6),(3,4),(4,15),(5,9),(6,6),(7,4),(8,33),(9,36),(10,90),(11,42)],[(1,18),(2,53),(3,93),(4,72),(5,60),(6,6),(7,126)]⟩)) (by decide +kernel)

private theorem c26_6 {μ : GridPt → ℕ} (h : Frame shape74 26 μ)
    (hm : Nine.Quad.LE ⟨10,5,11,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨3,[-49,-46,-22,-49,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,36),(10,92),(11,34)],[(1,18),(2,22),(3,90),(4,90),(5,60),(6,6),(7,126)]⟩)) (by decide +kernel)

private theorem c27_0 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨5,8,8,9⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨6,[-96,-86,-36,-96,-22,13,-2],[(0,24),(1,15),(2,6),(4,24),(5,15),(6,6),(8,30),(9,75),(10,132),(11,126)],[(1,72),(2,432),(3,252),(4,180),(5,36),(6,12),(7,252)]⟩)) (by decide +kernel)

private theorem c27_1 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨6,8,7,9⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-106,-92,-36,-106,-22,13,-2],[(0,22),(1,13),(2,4),(4,22),(5,13),(6,4),(8,32),(9,77),(10,129),(11,138)],[(1,84),(2,504),(3,294),(4,201),(5,42),(6,14),(7,294)]⟩)) (by decide +kernel)

private theorem c27_2 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨7,8,7,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-167,-145,-57,-167,-35,21,-3],[(0,35),(1,21),(2,6),(4,35),(5,21),(6,6),(8,72),(9,122),(10,202),(11,195)],[(1,132),(2,616),(3,462),(4,315),(5,132),(6,22),(7,462)]⟩)) (by decide +kernel)

private theorem c27_3 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨7,8,8,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-167,-145,-57,-167,-35,21,-3],[(0,35),(1,18),(2,6),(4,35),(5,18),(6,6),(8,72),(9,119),(10,224),(11,167)],[(1,132),(2,427),(3,462),(4,330),(5,97),(6,22),(7,462)]⟩)) (by decide +kernel)

private theorem c27_4 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨7,9,6,8⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨11,[-167,-145,-57,-167,-35,21,-3],[(0,35),(1,21),(2,6),(4,35),(5,21),(6,6),(8,72),(9,144),(10,180),(11,195)],[(1,220),(2,616),(3,462),(4,315),(5,132),(6,22),(7,462)]⟩)) (by decide +kernel)

private theorem c27_5 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨8,10,5,9⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨3,[-61,-54,-26,-56,-11,6,-1],[(0,20),(1,16),(2,11),(3,5),(4,20),(5,16),(6,11),(7,5),(8,34),(9,60),(10,65),(11,79)],[(1,60),(2,216),(3,126),(4,60),(5,36),(6,6),(7,126)]⟩)) (by decide +kernel)

private theorem c27_6 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨9,5,11,5⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨3,[-49,-42,-18,-47,-10,6,-1],[(0,12),(1,6),(2,3),(3,1),(4,12),(5,6),(6,3),(7,1),(8,28),(9,30),(10,84),(11,36)],[(1,18),(2,49),(3,126),(4,90),(5,60),(6,6),(7,126)]⟩)) (by decide +kernel)

private theorem c27_7 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨9,7,8,7⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨7,[-127,-113,-48,-118,-26,15,-2],[(0,34),(1,22),(2,13),(3,9),(4,34),(5,22),(6,13),(7,9),(8,78),(9,98),(10,167),(11,127)],[(1,84),(2,294),(3,294),(4,210),(5,140),(6,14),(7,294)]⟩)) (by decide +kernel)

private theorem c27_8 {μ : GridPt → ℕ} (h : Frame shape74 27 μ)
    (hm : Nine.Quad.LE ⟨10,5,12,4⟩ (Third.orders μ)) : False :=
  reject h hm (p:=(.done ⟨3,[-53,-46,-22,-49,-10,6,-1],[(0,16),(1,8),(2,5),(3,3),(4,16),(5,8),(6,5),(7,3),(8,32),(9,36),(10,98),(11,34)],[(1,18),(2,22),(3,114),(4,90),(5,60),(6,6),(7,126)]⟩)) (by decide +kernel)

theorem closed74 : Excluded shape74 := by
  intro μ d hl hu h hm
  have hd : d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 ∨ d=26 ∨ d=27 := by omega
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact c21_0 h hm
    · exact c21_1 h hm
    · exact c21_2 h hm
    · exact c21_3 h hm
    · exact c21_4 h hm
    · exact c21_5 h hm
    · exact c21_6 h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm
    · exact c22_0 h hm
    · exact c22_1 h hm
    · exact c22_2 h hm
    · exact c22_3 h hm
    · exact c22_4 h hm
    · exact c22_5 h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact c23_0 h hm
    · exact c23_1 h hm
    · exact c23_2 h hm
    · exact c23_3 h hm
    · exact c23_4 h hm
    · exact c23_5 h hm
    · exact c23_6 h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact c24_0 h hm
    · exact c24_1 h hm
    · exact c24_2 h hm
    · exact c24_3 h hm
    · exact c24_4 h hm
    · exact c24_5 h hm
    · exact c24_6 h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
    · exact c25_0 h hm
    · exact c25_1 h hm
    · exact c25_2 h hm
    · exact c25_3 h hm
    · exact c25_4 h hm
    · exact c25_5 h hm
    · exact c25_6 h hm
    · exact c25_7 h hm
    · exact c25_8 h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm
    · exact c26_0 h hm
    · exact c26_1 h hm
    · exact c26_2 h hm
    · exact c26_3 h hm
    · exact c26_4 h hm
    · exact c26_5 h hm
    · exact c26_6 h hm
  · simp only [High.Extended.Orders] at hm
    rcases hm with hm|hm|hm|hm|hm|hm|hm|hm|hm
    · exact c27_0 h hm
    · exact c27_1 h hm
    · exact c27_2 h hm
    · exact c27_3 h hm
    · exact c27_4 h hm
    · exact c27_5 h hm
    · exact c27_6 h hm
    · exact c27_7 h hm
    · exact c27_8 h hm

end Erdos699.Peaks.Eight.Quint.Geo.RowProfile
