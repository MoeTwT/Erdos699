module

public import Erdos699.EightBalance26Bounds

/-! # Balanced row inequalities for twenty-six marks, group C -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Nine
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {x : Quad} (h : Bounds26 x)
include h

private theorem case11344175 (ha : Applies ⟨1,1,3,4,4,1,7,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,9,28,28,6,25,25⟩ (by decide +kernel)).times 424
  have a1 := (ha.lower ⟨7,8,9,28,28,5,25,26⟩ (by decide +kernel)).times 576
  have lo := (((a0).plus (a1)).plus (h.lowerD.times 367920)).plus (h.lower87.times 4200)
  have hi := ((((h.rowD.times 782040).plus (h.upperA.times 2520)).plus (h.upperB.times 5040)).plus (h.upperC.times 5880)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11344247 (ha : Applies ⟨1,1,3,4,4,2,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,9,28,28,6,24,27⟩ (by decide +kernel)).times 76
  have a1 := (ha.lower ⟨7,7,9,28,28,8,24,25⟩ (by decide +kernel)).times 24
  have lo := (a0).plus (a1)
  have hi := (h.base.p4.times 43680).plus (h.rowC.times 23520)
  exact lo.clash hi (by decide +kernel)

private theorem case11344256 (ha : Applies ⟨1,1,3,4,4,2,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,28,7,26,24⟩ (by decide +kernel)).times 126
  have a1 := (ha.lower ⟨7,7,9,28,28,7,26,25⟩ (by decide +kernel)).times 874
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p4.times 425040).plus (h.rowC.times 181440)).plus (h.rowD.times 105840)).plus (h.upperA.times 3360)).plus (h.upperB.times 5040)).plus (h.upperC.times 5040)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11344265 (ha : Applies ⟨1,1,3,4,4,2,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,28,7,24,26⟩ (by decide +kernel)).times 126
  have a1 := (ha.lower ⟨7,7,9,28,28,7,25,26⟩ (by decide +kernel)).times 874
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p4.times 425040).plus (h.rowC.times 181440)).plus (h.rowD.times 105840)).plus (h.upperA.times 3360)).plus (h.upperB.times 5040)).plus (h.upperC.times 5040)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11344274 (ha : Applies ⟨1,1,3,4,4,2,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,9,28,28,6,27,24⟩ (by decide +kernel)).times 76
  have a1 := (ha.lower ⟨7,7,9,28,28,8,25,24⟩ (by decide +kernel)).times 24
  have lo := (a0).plus (a1)
  have hi := (h.base.p4.times 43680).plus (h.rowC.times 23520)
  exact lo.clash hi (by decide +kernel)

private theorem case11344346 (ha : Applies ⟨1,1,3,4,4,3,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,9,28,28,9,25,24⟩ (by decide +kernel)).times 2
  have a1 := (ha.lower ⟨7,7,9,28,28,9,24,24⟩ (by decide +kernel)).times 8
  have lo := (a0).plus (a1)
  have hi := (((((h.base.p4.times 5040).plus (h.rowC.times 1680)).plus (h.upperA.times 1680)).plus (h.upperB.times 5040)).plus (h.upperC.times 6720)).plus (h.upperD.times 5040)
  exact lo.clash hi (by decide +kernel)

private theorem case11344355 (ha : Applies ⟨1,1,3,4,4,3,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,9,28,28,7,25,25⟩ (by decide +kernel)).times 100
  have lo := a0
  have hi := ((((((h.base.p3.times 59640).plus (h.base.p4.times 16800)).plus (h.rowC.times 12600)).plus (h.upperA.times 1960)).plus (h.upperB.times 4200)).plus (h.upperC.times 4200)).plus (h.upperD.times 2520)
  exact lo.clash hi (by decide +kernel)

private theorem case11344364 (ha : Applies ⟨1,1,3,4,4,3,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,9,28,28,9,24,24⟩ (by decide +kernel)).times 10
  have lo := a0
  have hi := ((((((h.base.p3.times 1680).plus (h.base.p4.times 3360)).plus (h.rowC.times 1680)).plus (h.upperA.times 3360)).plus (h.upperB.times 6720)).plus (h.upperC.times 6720)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11344445 (ha : Applies ⟨1,1,3,4,4,4,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,6,28,28,8,24,25⟩ (by decide +kernel)).times 7
  have a1 := (ha.lower ⟨7,7,9,28,27,7,24,25⟩ (by decide +kernel)).times 3
  have lo := (a0).plus (a1)
  have hi := ((h.base.p3.times 7560).plus (h.base.p4.times 4200)).plus (h.upperA.times 210)
  exact lo.clash hi (by decide +kernel)

private theorem case11344454 (ha : Applies ⟨1,1,3,4,4,4,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,6,28,28,8,25,24⟩ (by decide +kernel)).times 7
  have a1 := (ha.lower ⟨7,7,9,28,27,7,25,24⟩ (by decide +kernel)).times 3
  have lo := (a0).plus (a1)
  have hi := ((h.base.p3.times 7560).plus (h.base.p4.times 4200)).plus (h.upperA.times 210)
  exact lo.clash hi (by decide +kernel)

private theorem case11344544 (ha : Applies ⟨1,1,3,4,4,5,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,7,28,27,6,24,24⟩ (by decide +kernel)).times 5
  have a1 := (ha.lower ⟨7,7,9,28,25,10,24,24⟩ (by decide +kernel)).times 5
  have lo := (a0).plus (a1)
  have hi := ((h.base.p3.times 10080).plus (h.base.p4.times 1680)).plus (h.upperD.times 560)
  exact lo.clash hi (by decide +kernel)

private theorem case11345147 (ha : Applies ⟨1,1,3,4,5,1,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,9,28,25,6,28,25⟩ (by decide +kernel)).times 424
  have a1 := (ha.lower ⟨7,8,9,28,26,5,28,25⟩ (by decide +kernel)).times 576
  have lo := (((a0).plus (a1)).plus (h.lowerD.times 367920)).plus (h.lower87.times 4200)
  have hi := ((((h.rowD.times 782040).plus (h.upperA.times 2520)).plus (h.upperB.times 5040)).plus (h.upperC.times 5880)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11345174 (ha : Applies ⟨1,1,3,4,5,1,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,9,28,25,6,25,28⟩ (by decide +kernel)).times 424
  have a1 := (ha.lower ⟨7,8,9,28,26,5,25,28⟩ (by decide +kernel)).times 576
  have lo := (((a0).plus (a1)).plus (h.lowerD.times 367920)).plus (h.lower87.times 4200)
  have hi := ((((h.rowD.times 782040).plus (h.upperA.times 2520)).plus (h.upperB.times 5040)).plus (h.upperC.times 5880)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11345246 (ha : Applies ⟨1,1,3,4,5,2,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,26,7,28,24⟩ (by decide +kernel)).times 126
  have a1 := (ha.lower ⟨7,7,9,28,26,7,28,25⟩ (by decide +kernel)).times 874
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p4.times 425040).plus (h.rowC.times 181440)).plus (h.rowD.times 105840)).plus (h.upperA.times 3360)).plus (h.upperB.times 5040)).plus (h.upperC.times 5040)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case11345345 (ha : Applies ⟨1,1,3,4,5,3,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,9,28,25,7,28,25⟩ (by decide +kernel)).times 100
  have lo := a0
  have hi := ((((((h.base.p3.times 59640).plus (h.base.p4.times 16800)).plus (h.rowC.times 12600)).plus (h.upperA.times 1960)).plus (h.upperB.times 4200)).plus (h.upperC.times 4200)).plus (h.upperD.times 2520)
  exact lo.clash hi (by decide +kernel)

private theorem case11345354 (ha : Applies ⟨1,1,3,4,5,3,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,9,28,25,7,25,28⟩ (by decide +kernel)).times 100
  have lo := a0
  have hi := ((((((h.base.p3.times 59640).plus (h.base.p4.times 16800)).plus (h.rowC.times 12600)).plus (h.upperA.times 1960)).plus (h.upperB.times 4200)).plus (h.upperC.times 4200)).plus (h.upperD.times 2520)
  exact lo.clash hi (by decide +kernel)

private theorem case11345444 (ha : Applies ⟨1,1,3,4,5,4,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,6,28,25,8,28,24⟩ (by decide +kernel)).times 7
  have a1 := (ha.lower ⟨7,7,9,28,25,7,27,24⟩ (by decide +kernel)).times 3
  have lo := (a0).plus (a1)
  have hi := ((h.base.p3.times 7560).plus (h.base.p4.times 4200)).plus (h.upperA.times 210)
  exact lo.clash hi (by decide +kernel)

private theorem case12144158 (ha : Applies ⟨1,2,1,4,4,1,5,8⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,29,27,7,25,24⟩ (by decide +kernel)).times 10
  have lo := a0
  have hi := h.rowA.times 8400
  exact lo.clash hi (by decide +kernel)

private theorem case12144248 (ha : Applies ⟨1,2,1,4,4,2,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,28,8,24,24⟩ (by decide +kernel)).times 50
  have a1 := (ha.lower ⟨7,8,8,28,28,8,24,24⟩ (by decide +kernel)).times 50
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p2.times 840).plus (h.base.p5.times 57960)).plus (h.rowA.times 34440)).plus (h.upperA.times 9240)).plus (h.upperB.times 17640)).plus (h.upperC.times 22680)).plus (h.upperD.times 15960)
  exact lo.clash hi (by decide +kernel)

private theorem case12144347 (ha : Applies ⟨1,2,1,4,4,3,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,7,28,28,6,27,22⟩ (by decide +kernel)).times 30
  have a1 := (ha.lower ⟨8,8,7,28,27,6,24,27⟩ (by decide +kernel)).times 70
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p2.times 1680).plus (h.base.p5.times 93240)).plus (h.rowA.times 1680)).plus (h.upperA.times 7560)).plus (h.upperB.times 13440)).plus (h.upperC.times 15960)).plus (h.upperD.times 10920)
  exact lo.clash hi (by decide +kernel)

private theorem case12144374 (ha : Applies ⟨1,2,1,4,4,3,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,7,28,28,6,22,27⟩ (by decide +kernel)).times 30
  have a1 := (ha.lower ⟨8,8,7,28,27,6,27,24⟩ (by decide +kernel)).times 70
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p2.times 1680).plus (h.base.p5.times 93240)).plus (h.rowA.times 1680)).plus (h.upperA.times 7560)).plus (h.upperB.times 13440)).plus (h.upperC.times 15960)).plus (h.upperD.times 10920)
  exact lo.clash hi (by decide +kernel)

private theorem case12144446 (ha : Applies ⟨1,2,1,4,4,4,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,7,28,28,7,26,24⟩ (by decide +kernel)).times 6
  have a1 := (ha.lower ⟨8,8,7,28,28,6,24,24⟩ (by decide +kernel)).times 4
  have a2 := (ha.lower ⟨7,7,7,28,28,5,26,24⟩ (by decide +kernel)).times 1
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := ((((h.base.p5.times 10920).plus (h.upperA.times 3990)).plus (h.upperB.times 9660)).plus (h.upperC.times 13440)).plus (h.upperD.times 10080)
  exact lo.clash hi (by decide +kernel)

private theorem case12144455 (ha : Applies ⟨1,2,1,4,4,4,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,7,28,28,7,25,25⟩ (by decide +kernel)).times 44
  have a1 := (ha.lower ⟨7,8,7,28,28,7,25,25⟩ (by decide +kernel)).times 56
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p0.times 6720).plus (h.base.p2.times 840)).plus (h.base.p5.times 103320)).plus (h.upperA.times 9240)).plus (h.upperB.times 21000)).plus (h.upperC.times 25200)).plus (h.upperD.times 15960)
  exact lo.clash hi (by decide +kernel)

def group26C : List Rows :=
  [⟨1,1,3,4,4,1,7,5⟩,
   ⟨1,1,3,4,4,2,4,7⟩,
   ⟨1,1,3,4,4,2,5,6⟩,
   ⟨1,1,3,4,4,2,6,5⟩,
   ⟨1,1,3,4,4,2,7,4⟩,
   ⟨1,1,3,4,4,3,4,6⟩,
   ⟨1,1,3,4,4,3,5,5⟩,
   ⟨1,1,3,4,4,3,6,4⟩,
   ⟨1,1,3,4,4,4,4,5⟩,
   ⟨1,1,3,4,4,4,5,4⟩,
   ⟨1,1,3,4,4,5,4,4⟩,
   ⟨1,1,3,4,5,1,4,7⟩,
   ⟨1,1,3,4,5,1,7,4⟩,
   ⟨1,1,3,4,5,2,4,6⟩,
   ⟨1,1,3,4,5,3,4,5⟩,
   ⟨1,1,3,4,5,3,5,4⟩,
   ⟨1,1,3,4,5,4,4,4⟩,
   ⟨1,2,1,4,4,1,5,8⟩,
   ⟨1,2,1,4,4,2,4,8⟩,
   ⟨1,2,1,4,4,3,4,7⟩,
   ⟨1,2,1,4,4,3,7,4⟩,
   ⟨1,2,1,4,4,4,4,6⟩,
   ⟨1,2,1,4,4,4,5,5⟩]

theorem exclude26C : ∀ s ∈ group26C, ¬ Applies s x := by
  simp only [group26C,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case11344175 h,
    case11344247 h,
    case11344256 h,
    case11344265 h,
    case11344274 h,
    case11344346 h,
    case11344355 h,
    case11344364 h,
    case11344445 h,
    case11344454 h,
    case11344544 h,
    case11345147 h,
    case11345174 h,
    case11345246 h,
    case11345345 h,
    case11345354 h,
    case11345444 h,
    case12144158 h,
    case12144248 h,
    case12144347 h,
    case12144374 h,
    case12144446 h,
    case12144455 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
