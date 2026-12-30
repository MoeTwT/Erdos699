module

public import Erdos699.EightBalance26Bounds

/-! # Balanced row inequalities for twenty-six marks, group D -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Nine
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {x : Quad} (h : Bounds26 x)
include h

private theorem case12144464 (ha : Applies ⟨1,2,1,4,4,4,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,7,28,28,8,24,24⟩ (by decide +kernel)).times 4
  have a1 := (ha.lower ⟨7,7,7,28,28,5,24,26⟩ (by decide +kernel)).times 4
  have a2 := (ha.lower ⟨7,6,7,28,28,7,24,26⟩ (by decide +kernel)).times 2
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := ((((h.base.p5.times 10920).plus (h.upperA.times 2940)).plus (h.upperB.times 6720)).plus (h.upperC.times 7560)).plus (h.upperD.times 4200)
  exact lo.clash hi (by decide +kernel)

private theorem case12144545 (ha : Applies ⟨1,2,1,4,4,5,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,7,28,28,7,24,25⟩ (by decide +kernel)).times 9
  have a1 := (ha.lower ⟨8,6,7,28,26,10,24,25⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (((h.base.p5.times 11760).plus (h.upperA.times 504)).plus (h.upperB.times 1680)).plus (h.upperC.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12144554 (ha : Applies ⟨1,2,1,4,4,5,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,7,28,28,7,25,24⟩ (by decide +kernel)).times 9
  have a1 := (ha.lower ⟨8,6,7,28,26,10,25,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (((h.base.p5.times 11760).plus (h.upperA.times 504)).plus (h.upperB.times 1680)).plus (h.upperC.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12144644 (ha : Applies ⟨1,2,1,4,4,6,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,7,28,26,10,24,24⟩ (by decide +kernel)).times 8
  have a1 := (ha.lower ⟨7,8,7,28,26,6,24,24⟩ (by decide +kernel)).times 1
  have a2 := (ha.lower ⟨8,6,7,28,26,6,24,24⟩ (by decide +kernel)).times 2
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := ((((h.base.p5.times 10920).plus (h.upperA.times 2800)).plus (h.upperB.times 6720)).plus (h.upperC.times 11760)).plus (h.upperD.times 10080)
  exact lo.clash hi (by decide +kernel)

private theorem case12145148 (ha : Applies ⟨1,2,1,4,5,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,29,25,7,27,24⟩ (by decide +kernel)).times 10
  have lo := a0
  have hi := h.rowA.times 8400
  exact lo.clash hi (by decide +kernel)

private theorem case12145445 (ha : Applies ⟨1,2,1,4,5,4,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,7,28,25,7,28,25⟩ (by decide +kernel)).times 44
  have a1 := (ha.lower ⟨7,8,7,28,25,7,28,25⟩ (by decide +kernel)).times 56
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p0.times 6720).plus (h.base.p2.times 840)).plus (h.base.p5.times 103320)).plus (h.upperA.times 9240)).plus (h.upperB.times 21000)).plus (h.upperC.times 25200)).plus (h.upperD.times 15960)
  exact lo.clash hi (by decide +kernel)

private theorem case12145454 (ha : Applies ⟨1,2,1,4,5,4,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,7,28,25,7,25,28⟩ (by decide +kernel)).times 31
  have a1 := (ha.lower ⟨7,8,7,28,25,7,25,28⟩ (by decide +kernel)).times 56
  have a2 := (ha.lower ⟨8,8,6,28,26,7,25,27⟩ (by decide +kernel)).times 14
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 1680).plus (h.base.p5.times 98280)
  exact lo.clash hi (by decide +kernel)

private theorem case12145544 (ha : Applies ⟨1,2,1,4,5,5,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,7,28,25,7,28,24⟩ (by decide +kernel)).times 9
  have a1 := (ha.lower ⟨8,6,7,28,25,10,26,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (((h.base.p5.times 11760).plus (h.upperA.times 504)).plus (h.upperB.times 1680)).plus (h.upperC.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12244148 (ha : Applies ⟨1,2,2,4,4,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,8,28,28,6,28,24⟩ (by decide +kernel)).times 2
  have a1 := (ha.lower ⟨6,8,8,28,28,5,28,24⟩ (by decide +kernel)).times 8
  have lo := (a0).plus (a1)
  have hi := (((((h.base.p1.times 4200).plus (h.rowA.times 840)).plus (h.rowB.times 4200)).plus (h.upperB.times 840)).plus (h.upperC.times 840)).plus (h.upperD.times 1680)
  exact lo.clash hi (by decide +kernel)

private theorem case12244346 (ha : Applies ⟨1,2,2,4,4,3,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,8,28,28,6,28,24⟩ (by decide +kernel)).times 61
  have a1 := (ha.lower ⟨6,9,7,28,28,6,27,24⟩ (by decide +kernel)).times 39
  have lo := (a0).plus (a1)
  have hi := ((((h.base.p2.times 4200).plus (h.base.p5.times 10920)).plus (h.rowA.times 2520)).plus (h.upperA.times 840)).plus (h.upperD.times 1260)
  exact lo.clash hi (by decide +kernel)

private theorem case12244364 (ha : Applies ⟨1,2,2,4,4,3,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,8,28,28,6,24,28⟩ (by decide +kernel)).times 61
  have a1 := (ha.lower ⟨6,9,7,28,28,6,24,27⟩ (by decide +kernel)).times 39
  have lo := (a0).plus (a1)
  have hi := ((((h.base.p2.times 4200).plus (h.base.p5.times 10920)).plus (h.rowA.times 2520)).plus (h.upperA.times 840)).plus (h.upperD.times 1260)
  exact lo.clash hi (by decide +kernel)

private theorem case12244445 (ha : Applies ⟨1,2,2,4,4,4,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨6,8,7,28,28,5,26,25⟩ (by decide +kernel)).times 19
  have a1 := (ha.lower ⟨5,8,7,28,28,8,26,25⟩ (by decide +kernel)).times 57
  have a2 := (ha.lower ⟨5,8,8,28,28,6,26,25⟩ (by decide +kernel)).times 24
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 4200).plus (h.base.p5.times 14280)
  exact lo.clash hi (by decide +kernel)

private theorem case12244454 (ha : Applies ⟨1,2,2,4,4,4,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,7,28,28,8,25,26⟩ (by decide +kernel)).times 321
  have a1 := (ha.lower ⟨5,8,8,28,28,6,25,26⟩ (by decide +kernel)).times 328
  have a2 := (ha.lower ⟨6,8,8,28,28,7,26,24⟩ (by decide +kernel)).times 351
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 38640).plus (h.base.p5.times 199080)
  exact lo.clash hi (by decide +kernel)

private theorem case12244544 (ha : Applies ⟨1,2,2,4,4,5,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,8,28,28,9,24,24⟩ (by decide +kernel)).times 67
  have a1 := (ha.lower ⟨6,8,6,28,28,10,24,24⟩ (by decide +kernel)).times 18
  have a2 := (ha.lower ⟨6,8,8,28,28,6,24,24⟩ (by decide +kernel)).times 15
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 4200).plus (h.base.p5.times 19320)
  exact lo.clash hi (by decide +kernel)

private theorem case12245444 (ha : Applies ⟨1,2,2,4,5,4,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,7,28,25,8,28,26⟩ (by decide +kernel)).times 321
  have a1 := (ha.lower ⟨5,8,8,28,25,6,28,26⟩ (by decide +kernel)).times 328
  have a2 := (ha.lower ⟨6,8,8,28,26,7,28,24⟩ (by decide +kernel)).times 351
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 38640).plus (h.base.p5.times 199080)
  exact lo.clash hi (by decide +kernel)

private theorem case12344147 (ha : Applies ⟨1,2,3,4,4,1,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨6,8,9,28,28,6,26,25⟩ (by decide +kernel)).times 74
  have a1 := (ha.lower ⟨6,8,9,28,28,5,28,23⟩ (by decide +kernel)).times 26
  have lo := ((a0).plus (a1)).plus (h.lowerD.times 29400)
  have hi := (h.rowB.times 59640).plus (h.rowD.times 10920)
  exact lo.clash hi (by decide +kernel)

private theorem case12344174 (ha : Applies ⟨1,2,3,4,4,1,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨6,8,9,28,28,6,25,26⟩ (by decide +kernel)).times 74
  have a1 := (ha.lower ⟨6,8,9,28,28,5,23,28⟩ (by decide +kernel)).times 26
  have lo := ((a0).plus (a1)).plus (h.lowerD.times 29400)
  have hi := (h.rowB.times 59640).plus (h.rowD.times 10920)
  exact lo.clash hi (by decide +kernel)

private theorem case12344246 (ha : Applies ⟨1,2,3,4,4,2,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨6,8,9,28,28,6,27,24⟩ (by decide +kernel)).times 3283
  have a1 := (ha.lower ⟨5,9,7,28,28,6,28,24⟩ (by decide +kernel)).times 6717
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p2.times 189840).plus (h.base.p4.times 2842560)).plus (h.rowB.times 1891680)).plus (h.upperA.times 8400)).plus (h.upperB.times 23940)).plus (h.upperC.times 27720)).plus (h.upperD.times 18480)
  exact lo.clash hi (by decide +kernel)

private theorem case12344264 (ha : Applies ⟨1,2,3,4,4,2,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨6,8,9,28,28,6,24,27⟩ (by decide +kernel)).times 3283
  have a1 := (ha.lower ⟨5,9,7,28,28,6,24,28⟩ (by decide +kernel)).times 6717
  have lo := (a0).plus (a1)
  have hi := ((((((h.base.p2.times 189840).plus (h.base.p4.times 2842560)).plus (h.rowB.times 1891680)).plus (h.upperA.times 8400)).plus (h.upperB.times 23940)).plus (h.upperC.times 27720)).plus (h.upperD.times 18480)
  exact lo.clash hi (by decide +kernel)

private theorem case12344345 (ha : Applies ⟨1,2,3,4,4,3,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,7,28,28,6,27,25⟩ (by decide +kernel)).times 57
  have a1 := (ha.lower ⟨5,10,9,28,28,5,25,25⟩ (by decide +kernel)).times 42
  have a2 := (ha.lower ⟨5,9,9,28,28,7,25,25⟩ (by decide +kernel)).times 1
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 3360).plus (h.base.p4.times 21840)).plus (h.upperA.times 1960)).plus (h.upperB.times 3780)).plus (h.upperC.times 5040)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case12344354 (ha : Applies ⟨1,2,3,4,4,3,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,7,28,28,6,25,27⟩ (by decide +kernel)).times 57
  have a1 := (ha.lower ⟨5,10,9,28,28,5,25,25⟩ (by decide +kernel)).times 42
  have a2 := (ha.lower ⟨5,9,9,28,28,7,25,25⟩ (by decide +kernel)).times 1
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 3360).plus (h.base.p4.times 21840)).plus (h.upperA.times 1960)).plus (h.upperB.times 3780)).plus (h.upperC.times 5040)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

private theorem case12344444 (ha : Applies ⟨1,2,3,4,4,4,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,7,9,28,28,8,25,24⟩ (by decide +kernel)).times 2
  have a1 := (ha.lower ⟨5,8,9,28,28,6,25,24⟩ (by decide +kernel)).times 61
  have a2 := (ha.lower ⟨4,8,7,28,28,8,26,24⟩ (by decide +kernel)).times 37
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 4200).plus (h.base.p4.times 7560)
  exact lo.clash hi (by decide +kernel)

private theorem case12345344 (ha : Applies ⟨1,2,3,4,5,3,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,8,7,28,25,6,28,27⟩ (by decide +kernel)).times 57
  have a1 := (ha.lower ⟨5,10,9,28,25,5,28,25⟩ (by decide +kernel)).times 42
  have a2 := (ha.lower ⟨5,9,9,28,25,7,28,25⟩ (by decide +kernel)).times 1
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 3360).plus (h.base.p4.times 21840)).plus (h.upperA.times 1960)).plus (h.upperB.times 3780)).plus (h.upperC.times 5040)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

def group26D : List Rows :=
  [⟨1,2,1,4,4,4,6,4⟩,
   ⟨1,2,1,4,4,5,4,5⟩,
   ⟨1,2,1,4,4,5,5,4⟩,
   ⟨1,2,1,4,4,6,4,4⟩,
   ⟨1,2,1,4,5,1,4,8⟩,
   ⟨1,2,1,4,5,4,4,5⟩,
   ⟨1,2,1,4,5,4,5,4⟩,
   ⟨1,2,1,4,5,5,4,4⟩,
   ⟨1,2,2,4,4,1,4,8⟩,
   ⟨1,2,2,4,4,3,4,6⟩,
   ⟨1,2,2,4,4,3,6,4⟩,
   ⟨1,2,2,4,4,4,4,5⟩,
   ⟨1,2,2,4,4,4,5,4⟩,
   ⟨1,2,2,4,4,5,4,4⟩,
   ⟨1,2,2,4,5,4,4,4⟩,
   ⟨1,2,3,4,4,1,4,7⟩,
   ⟨1,2,3,4,4,1,7,4⟩,
   ⟨1,2,3,4,4,2,4,6⟩,
   ⟨1,2,3,4,4,2,6,4⟩,
   ⟨1,2,3,4,4,3,4,5⟩,
   ⟨1,2,3,4,4,3,5,4⟩,
   ⟨1,2,3,4,4,4,4,4⟩,
   ⟨1,2,3,4,5,3,4,4⟩]

theorem exclude26D : ∀ s ∈ group26D, ¬ Applies s x := by
  simp only [group26D,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case12144464 h,
    case12144545 h,
    case12144554 h,
    case12144644 h,
    case12145148 h,
    case12145445 h,
    case12145454 h,
    case12145544 h,
    case12244148 h,
    case12244346 h,
    case12244364 h,
    case12244445 h,
    case12244454 h,
    case12244544 h,
    case12245444 h,
    case12344147 h,
    case12344174 h,
    case12344246 h,
    case12344264 h,
    case12344345 h,
    case12344354 h,
    case12344444 h,
    case12345344 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
