module

public import Erdos699.EightCommonPeaks
public import Erdos699.EightCuts237FifthD
public import Erdos699.EightCuts237Fourth
public import Erdos699.EightCuts237Second
public import Erdos699.EightCuts237SixthB
public import Erdos699.EightCuts237SixthC
public import Erdos699.EightCuts237SixthD
public import Erdos699.EightCuts237Third
public import Erdos699.EightEarlyGridBounds
public import Erdos699.EightJointSlots

/-!
# Position-independent estimates for 6210, entries 97 through 131
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord6210.Legacy
open Slots Nine Nine.Combine Fourteen ProductBound

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def cut97 : Row := ⟨⟨1,1,0,1⟩, ⟨633073,802720,0,812464⟩, 2246144⟩

theorem bound97 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut97.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut74 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut97, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut98 : Row := ⟨⟨1,1,0,1⟩, ⟨615654,914455,0,790108⟩, 2294588⟩

theorem bound98 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut98.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut75 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut98, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut99 : Row := ⟨⟨1,1,0,1⟩, ⟨586079,854602,0,855574⟩, 2279454⟩

theorem bound99 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut99.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut83 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut99, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut100 : Row := ⟨⟨1,1,0,1⟩, ⟨620755,787100,0,827774⟩, 2235625⟩

theorem bound100 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut100.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut89 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut100, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut101 : Row := ⟨⟨1,1,0,1⟩, ⟨630371,799293,0,815125⟩, 2243829⟩

theorem bound101 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut101.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut90 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut101, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut102 : Row := ⟨⟨1,1,0,1⟩, ⟨638084,809073,0,806099⟩, 2250896⟩

theorem bound102 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut102.holds (levels n) := by
  have h := Grid.StrongerFifthD.cut92 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut102, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut103 : Row := ⟨⟨1,1,0,1⟩, ⟨551976,863199,0,888436⟩, 2288782⟩

theorem bound103 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut103.holds (levels n) := by
  have h := Grid.StrongerFourth.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut103, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut104 : Row := ⟨⟨1,1,0,1⟩, ⟨552146,886801,0,826705⟩, 2254723⟩

theorem bound104 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut104.holds (levels n) := by
  have h := Grid.StrongerSecond.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut104, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut105 : Row := ⟨⟨1,1,0,1⟩, ⟨643430,815852,0,812853⟩, 2263168⟩

theorem bound105 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut105.holds (levels n) := by
  have h := Grid.StrongerSecond.cut17 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut105, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut106 : Row := ⟨⟨1,1,0,1⟩, ⟨562499,832105,0,877298⟩, 2262240⟩

theorem bound106 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut106.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut26 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut106, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut107 : Row := ⟨⟨1,1,0,1⟩, ⟨557274,824376,0,869150⟩, 2250517⟩

theorem bound107 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut107.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut28 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut107, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut108 : Row := ⟨⟨1,1,0,1⟩, ⟨625673,793336,0,823733⟩, 2240846⟩

theorem bound108 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut108.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut29 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut108, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut109 : Row := ⟨⟨1,1,0,1⟩, ⟨624999,792481,0,822845⟩, 2239509⟩

theorem bound109 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut109.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut30 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut109, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut110 : Row := ⟨⟨1,1,0,1⟩, ⟨601414,762576,0,873987⟩, 2220769⟩

theorem bound110 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut110.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut31 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut110, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut111 : Row := ⟨⟨1,1,0,1⟩, ⟨621402,787921,0,827022⟩, 2236219⟩

theorem bound111 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut111.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut35 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut111, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut112 : Row := ⟨⟨1,1,0,1⟩, ⟨614151,778726,0,839582⟩, 2230215⟩

theorem bound112 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut112.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut36 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut112, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut113 : Row := ⟨⟨1,1,0,1⟩, ⟨608694,771807,0,846275⟩, 2223909⟩

theorem bound113 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut113.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut38 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut113, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut114 : Row := ⟨⟨1,1,0,1⟩, ⟨607813,770690,0,845050⟩, 2222138⟩

theorem bound114 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut114.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut39 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut114, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut115 : Row := ⟨⟨1,1,0,1⟩, ⟨603772,765566,0,847503⟩, 2216453⟩

theorem bound115 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut115.holds (levels n) := by
  have h := Grid.StrongerSixthB.cut41 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut115, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut116 : Row := ⟨⟨1,1,0,1⟩, ⟨621281,787767,0,831259⟩, 2237835⟩

theorem bound116 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut116.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut48 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut116, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut117 : Row := ⟨⟨1,1,0,1⟩, ⟨620461,786727,0,830161⟩, 2236201⟩

theorem bound117 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut117.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut50 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut117, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut118 : Row := ⟨⟨1,1,0,1⟩, ⟨628098,796410,0,816685⟩, 2240801⟩

theorem bound118 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut118.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut53 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut118, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut119 : Row := ⟨⟨1,1,0,1⟩, ⟨623228,790236,0,827096⟩, 2238917⟩

theorem bound119 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut119.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut54 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut119, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut120 : Row := ⟨⟨1,1,0,1⟩, ⟨626630,794550,0,820949⟩, 2240364⟩

theorem bound120 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut120.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut68 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut120, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut121 : Row := ⟨⟨1,1,0,1⟩, ⟨616928,782248,0,837775⟩, 2233466⟩

theorem bound121 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut121.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut69 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut121, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut122 : Row := ⟨⟨1,1,0,1⟩, ⟨615603,780568,0,835976⟩, 2230818⟩

theorem bound122 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut122.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut70 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut122, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut123 : Row := ⟨⟨1,1,0,1⟩, ⟨615163,780010,0,835378⟩, 2229937⟩

theorem bound123 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut123.holds (levels n) := by
  have h := Grid.StrongerSixthC.cut71 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut123, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut124 : Row := ⟨⟨1,1,0,1⟩, ⟨617759,783301,0,832451⟩, 2232684⟩

theorem bound124 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut124.holds (levels n) := by
  have h := Grid.StrongerSixthD.cut78 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut124, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut125 : Row := ⟨⟨1,1,0,1⟩, ⟨584497,870017,0,913192⟩, 2317782⟩

theorem bound125 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut125.holds (levels n) := by
  have h := Grid.StrongerThird.cut0 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut125, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut126 : Row := ⟨⟨1,1,0,1⟩, ⟨558138,884630,0,887907⟩, 2297921⟩

theorem bound126 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut126.holds (levels n) := by
  have h := Grid.StrongerThird.cut18 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut126, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut127 : Row := ⟨⟨1,1,0,1⟩, ⟨554271,878501,0,881755⟩, 2288928⟩

theorem bound127 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut127.holds (levels n) := by
  have h := Grid.StrongerThird.cut19 hn ((by decide : 9 ≤ 14).trans hn14)
  simp only [Grid.Cut.holds, levels, Quad.pack] at h
  clear hn hn14
  simp only [cut127, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut128 : Row := ⟨⟨1,1,0,1⟩, ⟨579999,836860,0,853435⟩, 2260272⟩

theorem bound128 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut128.holds (levels n) := by
  have h := CommonPeaks.first hn ((show 9 ≤ 14 by decide).trans hn14)
  clear hn hn14
  simp only [cut128, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut129 : Row := ⟨⟨1,0,1,0⟩, ⟨835113,0,697475,0⟩, 1532588⟩

theorem bound129 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut129.holds (levels n) := by
  have h := Grid.edge hn hn14 (p:=2) (q:=5) (u:=835112) (v:=697474)
    (by decide) (by decide) (by decide +kernel)
  clear hn hn14
  simp only [cut129, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut130 : Row := ⟨⟨1,0,1,0⟩, ⟨747613,0,743222,0⟩, 1490835⟩

theorem bound130 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut130.holds (levels n) := by
  have h := Grid.edge hn hn14 (p:=2) (q:=5) (u:=747612) (v:=743221)
    (by decide) (by decide) (by decide +kernel)
  clear hn hn14
  simp only [cut130, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

def cut131 : Row := ⟨⟨1,0,1,0⟩, ⟨647613,0,880895,0⟩, 1528508⟩

theorem bound131 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    cut131.holds (levels n) := by
  have h := Grid.edge hn hn14 (p:=2) (q:=5) (u:=647612) (v:=880894)
    (by decide) (by decide) (by decide +kernel)
  clear hn hn14
  simp only [cut131, Row.holds, Row.value, levels, Quad.pack, one_mul, zero_mul, min_self]
  omega

end Erdos699.Peaks.Eight.Ord6210.Legacy
