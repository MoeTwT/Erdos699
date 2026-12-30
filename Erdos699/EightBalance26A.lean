module

public import Erdos699.EightBalance26Bounds

/-! # Balanced row inequalities for twenty-six marks, group A -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Nine
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {x : Quad} (h : Bounds26 x)
include h

private theorem case11144168 (ha : Applies ⟨1,1,1,4,4,1,6,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,28,7,24,24⟩ (by decide +kernel)).times 10
  have lo := a0
  have hi := (h.base.p0.times 42000).plus (h.base.p1.times 8400)
  exact lo.clash hi (by decide +kernel)

private theorem case11144177 (ha : Applies ⟨1,1,1,4,4,1,7,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,24,7,28,27⟩ (by decide +kernel)).times 10
  have lo := a0
  have hi := (h.base.p0.times 42000).plus (h.base.p1.times 8400)
  exact lo.clash hi (by decide +kernel)

private theorem case11144258 (ha : Applies ⟨1,1,1,4,4,2,5,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,6,28,28,8,25,24⟩ (by decide +kernel)).times 435
  have a1 := (ha.lower ⟨9,7,6,28,27,8,26,24⟩ (by decide +kernel)).times 565
  have lo := (a0).plus (a1)
  have hi := ((h.base.p0.times 1192800).plus (h.base.p2.times 65520)).plus (h.base.p5.times 11760)
  exact lo.clash hi (by decide +kernel)

private theorem case11144348 (ha : Applies ⟨1,1,1,4,4,3,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,28,7,25,24⟩ (by decide +kernel)).times 11
  have a1 := (ha.lower ⟨8,6,5,28,28,9,26,24⟩ (by decide +kernel)).times 22
  have a2 := (ha.lower ⟨8,7,5,28,28,9,25,24⟩ (by decide +kernel)).times 66
  have a3 := (ha.lower ⟨9,7,5,28,28,6,25,24⟩ (by decide +kernel)).times 2
  have lo := (((a0).plus (a1)).plus (a2)).plus (a3)
  have hi := h.base.p2.times 7560
  exact lo.clash hi (by decide +kernel)

private theorem case11144357 (ha : Applies ⟨1,1,1,4,4,3,5,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,28,9,25,25⟩ (by decide +kernel)).times 22
  have a1 := (ha.lower ⟨9,7,6,28,25,9,25,28⟩ (by decide +kernel)).times 70
  have a2 := (ha.lower ⟨9,6,6,28,26,9,25,28⟩ (by decide +kernel)).times 7
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 6720).plus (h.base.p5.times 18480)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 16800)
  exact lo.clash hi (by decide +kernel)

private theorem case11144366 (ha : Applies ⟨1,1,1,4,4,3,6,6⟩ x) : False := by
  have a0 := (ha.lower ⟨9,7,6,28,28,10,24,24⟩ (by decide +kernel)).times 627
  have a1 := (ha.lower ⟨9,7,6,28,28,7,26,24⟩ (by decide +kernel)).times 136
  have a2 := (ha.lower ⟨9,7,7,28,28,8,24,24⟩ (by decide +kernel)).times 236
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 70560).plus (h.base.p5.times 231840)
  exact lo.clash hi (by decide +kernel)

private theorem case11144375 (ha : Applies ⟨1,1,1,4,4,3,7,5⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,6,28,26,9,28,25⟩ (by decide +kernel)).times 7
  have a1 := (ha.lower ⟨8,7,6,28,28,9,25,25⟩ (by decide +kernel)).times 22
  have a2 := (ha.lower ⟨9,7,6,28,25,9,28,25⟩ (by decide +kernel)).times 70
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 6720).plus (h.base.p5.times 18480)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 16800)
  exact lo.clash hi (by decide +kernel)

private theorem case11144447 (ha : Applies ⟨1,1,1,4,4,4,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,28,8,24,26⟩ (by decide +kernel)).times 79
  have a1 := (ha.lower ⟨9,6,6,28,28,8,25,22⟩ (by decide +kernel)).times 21
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 52920)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 35280)
  exact lo.clash hi (by decide +kernel)

private theorem case11144456 (ha : Applies ⟨1,1,1,4,4,4,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,28,10,25,25⟩ (by decide +kernel)).times 792
  have a1 := (ha.lower ⟨9,6,6,28,27,11,25,24⟩ (by decide +kernel)).times 208
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 67200)
  have hi := (h.base.p2.times 56280).plus (h.base.p5.times 356160)
  exact lo.clash hi (by decide +kernel)

private theorem case11144465 (ha : Applies ⟨1,1,1,4,4,4,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,28,10,25,25⟩ (by decide +kernel)).times 792
  have a1 := (ha.lower ⟨9,6,6,28,27,11,24,25⟩ (by decide +kernel)).times 208
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 67200)
  have hi := (h.base.p2.times 56280).plus (h.base.p5.times 356160)
  exact lo.clash hi (by decide +kernel)

private theorem case11144474 (ha : Applies ⟨1,1,1,4,4,4,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,5,28,27,8,27,24⟩ (by decide +kernel)).times 12
  have a1 := (ha.lower ⟨8,6,6,28,28,8,26,24⟩ (by decide +kernel)).times 88
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 52920)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 32760)
  exact lo.clash hi (by decide +kernel)

private theorem case11144546 (ha : Applies ⟨1,1,1,4,4,5,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,5,28,28,9,25,24⟩ (by decide +kernel)).times 69
  have a1 := (ha.lower ⟨7,6,6,28,28,10,25,24⟩ (by decide +kernel)).times 31
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 62160)
  have hi := (((((h.base.p2.times 5880).plus (h.base.p5.times 19320)).plus (h.upperA.times 5208)).plus (h.upperB.times 12600)).plus (h.upperC.times 14280)).plus (h.upperD.times 8400)
  exact lo.clash hi (by decide +kernel)

private theorem case11144555 (ha : Applies ⟨1,1,1,4,4,5,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,27,10,25,25⟩ (by decide +kernel)).times 79
  have a1 := (ha.lower ⟨9,6,6,28,26,9,25,25⟩ (by decide +kernel)).times 21
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 56280)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 35280)
  exact lo.clash hi (by decide +kernel)

private theorem case11144564 (ha : Applies ⟨1,1,1,4,4,5,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,5,28,28,9,24,25⟩ (by decide +kernel)).times 69
  have a1 := (ha.lower ⟨7,6,6,28,28,10,24,25⟩ (by decide +kernel)).times 31
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 62160)
  have hi := (((((h.base.p2.times 5880).plus (h.base.p5.times 19320)).plus (h.upperA.times 5208)).plus (h.upperB.times 12600)).plus (h.upperC.times 14280)).plus (h.upperD.times 8400)
  exact lo.clash hi (by decide +kernel)

private theorem case11144645 (ha : Applies ⟨1,1,1,4,4,6,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,27,6,24,25⟩ (by decide +kernel)).times 88
  have a1 := (ha.lower ⟨9,6,5,28,26,8,24,25⟩ (by decide +kernel)).times 12
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 133560)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 32760)
  exact lo.clash hi (by decide +kernel)

private theorem case11144654 (ha : Applies ⟨1,1,1,4,4,6,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,27,6,25,24⟩ (by decide +kernel)).times 88
  have a1 := (ha.lower ⟨9,6,5,28,26,8,25,24⟩ (by decide +kernel)).times 12
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 133560)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 32760)
  exact lo.clash hi (by decide +kernel)

private theorem case11145158 (ha : Applies ⟨1,1,1,4,5,1,5,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,8,28,26,8,25,24⟩ (by decide +kernel)).times 10
  have lo := a0
  have hi := h.base.p0.times 67200
  exact lo.clash hi (by decide +kernel)

private theorem case11145248 (ha : Applies ⟨1,1,1,4,5,2,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,6,28,25,8,28,24⟩ (by decide +kernel)).times 435
  have a1 := (ha.lower ⟨9,7,6,28,26,8,27,24⟩ (by decide +kernel)).times 565
  have lo := (a0).plus (a1)
  have hi := ((h.base.p0.times 1192800).plus (h.base.p2.times 65520)).plus (h.base.p5.times 11760)
  exact lo.clash hi (by decide +kernel)

private theorem case11145347 (ha : Applies ⟨1,1,1,4,5,3,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,6,28,25,9,26,28⟩ (by decide +kernel)).times 7
  have a1 := (ha.lower ⟨8,7,6,28,25,9,28,25⟩ (by decide +kernel)).times 22
  have a2 := (ha.lower ⟨9,7,6,28,25,9,25,28⟩ (by decide +kernel)).times 70
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 6720).plus (h.base.p5.times 18480)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 16800)
  exact lo.clash hi (by decide +kernel)

private theorem case11145374 (ha : Applies ⟨1,1,1,4,5,3,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,6,28,25,9,28,26⟩ (by decide +kernel)).times 7
  have a1 := (ha.lower ⟨8,7,6,28,25,9,25,28⟩ (by decide +kernel)).times 22
  have a2 := (ha.lower ⟨9,7,6,28,25,9,28,25⟩ (by decide +kernel)).times 70
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 6720).plus (h.base.p5.times 18480)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 16800)
  exact lo.clash hi (by decide +kernel)

private theorem case11145446 (ha : Applies ⟨1,1,1,4,5,4,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,25,10,28,25⟩ (by decide +kernel)).times 792
  have a1 := (ha.lower ⟨9,6,6,28,25,11,27,24⟩ (by decide +kernel)).times 208
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 67200)
  have hi := (h.base.p2.times 56280).plus (h.base.p5.times 356160)
  exact lo.clash hi (by decide +kernel)

private theorem case11145455 (ha : Applies ⟨1,1,1,4,5,4,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,29,11,25,25⟩ (by decide +kernel)).times 792
  have a1 := (ha.lower ⟨9,6,6,28,29,8,25,25⟩ (by decide +kernel)).times 170
  have a2 := (ha.lower ⟨9,6,6,28,27,12,25,25⟩ (by decide +kernel)).times 38
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 56280).plus (h.base.p5.times 356160)
  exact lo.clash hi (by decide +kernel)

private theorem case11145464 (ha : Applies ⟨1,1,1,4,5,4,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,25,10,25,28⟩ (by decide +kernel)).times 792
  have a1 := (ha.lower ⟨9,6,6,28,25,11,24,27⟩ (by decide +kernel)).times 208
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 67200)
  have hi := (h.base.p2.times 56280).plus (h.base.p5.times 356160)
  exact lo.clash hi (by decide +kernel)

def group26A : List Rows :=
  [⟨1,1,1,4,4,1,6,8⟩,
   ⟨1,1,1,4,4,1,7,7⟩,
   ⟨1,1,1,4,4,2,5,8⟩,
   ⟨1,1,1,4,4,3,4,8⟩,
   ⟨1,1,1,4,4,3,5,7⟩,
   ⟨1,1,1,4,4,3,6,6⟩,
   ⟨1,1,1,4,4,3,7,5⟩,
   ⟨1,1,1,4,4,4,4,7⟩,
   ⟨1,1,1,4,4,4,5,6⟩,
   ⟨1,1,1,4,4,4,6,5⟩,
   ⟨1,1,1,4,4,4,7,4⟩,
   ⟨1,1,1,4,4,5,4,6⟩,
   ⟨1,1,1,4,4,5,5,5⟩,
   ⟨1,1,1,4,4,5,6,4⟩,
   ⟨1,1,1,4,4,6,4,5⟩,
   ⟨1,1,1,4,4,6,5,4⟩,
   ⟨1,1,1,4,5,1,5,8⟩,
   ⟨1,1,1,4,5,2,4,8⟩,
   ⟨1,1,1,4,5,3,4,7⟩,
   ⟨1,1,1,4,5,3,7,4⟩,
   ⟨1,1,1,4,5,4,4,6⟩,
   ⟨1,1,1,4,5,4,5,5⟩,
   ⟨1,1,1,4,5,4,6,4⟩]

theorem exclude26A : ∀ s ∈ group26A, ¬ Applies s x := by
  simp only [group26A,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case11144168 h,
    case11144177 h,
    case11144258 h,
    case11144348 h,
    case11144357 h,
    case11144366 h,
    case11144375 h,
    case11144447 h,
    case11144456 h,
    case11144465 h,
    case11144474 h,
    case11144546 h,
    case11144555 h,
    case11144564 h,
    case11144645 h,
    case11144654 h,
    case11145158 h,
    case11145248 h,
    case11145347 h,
    case11145374 h,
    case11145446 h,
    case11145455 h,
    case11145464 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
