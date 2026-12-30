module

public import Erdos699.EightBalance26Bounds

/-! # Balanced row inequalities for twenty-six marks, group B -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Nine
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {x : Quad} (h : Bounds26 x)
include h

private theorem case11145545 (ha : Applies ⟨1,1,1,4,5,5,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,25,10,27,25⟩ (by decide +kernel)).times 79
  have a1 := (ha.lower ⟨9,6,6,28,25,9,26,25⟩ (by decide +kernel)).times 21
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 56280)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 35280)
  exact lo.clash hi (by decide +kernel)

private theorem case11145554 (ha : Applies ⟨1,1,1,4,5,5,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,6,28,25,9,25,26⟩ (by decide +kernel)).times 21
  have a1 := (ha.lower ⟨8,6,6,28,25,10,25,27⟩ (by decide +kernel)).times 79
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 56280)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 35280)
  exact lo.clash hi (by decide +kernel)

private theorem case11145644 (ha : Applies ⟨1,1,1,4,5,6,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,25,6,27,24⟩ (by decide +kernel)).times 88
  have a1 := (ha.lower ⟨9,6,5,28,25,8,26,24⟩ (by decide +kernel)).times 12
  have lo := ((a0).plus (a1)).plus (h.lowerA.times 133560)
  have hi := (h.base.p2.times 5880).plus (h.base.p5.times 32760)
  exact lo.clash hi (by decide +kernel)

private theorem case11244158 (ha : Applies ⟨1,1,2,4,4,1,5,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,8,28,28,6,25,24⟩ (by decide +kernel)).times 57
  have a1 := (ha.lower ⟨7,9,8,28,27,6,26,24⟩ (by decide +kernel)).times 26
  have a2 := (ha.lower ⟨7,9,9,28,28,5,25,24⟩ (by decide +kernel)).times 17
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p0.times 51240).plus (h.rowD.times 73080)
  exact lo.clash hi (by decide +kernel)

private theorem case11244248 (ha : Applies ⟨1,1,2,4,4,2,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,8,28,28,8,24,24⟩ (by decide +kernel)).times 4
  have a1 := (ha.lower ⟨7,8,8,28,28,8,24,24⟩ (by decide +kernel)).times 5
  have a2 := (ha.lower ⟨7,7,9,28,28,7,25,24⟩ (by decide +kernel)).times 2
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.rowC.times 3360).plus (h.rowD.times 840)).plus (h.upperA.times 4200)).plus (h.upperB.times 7560)).plus (h.upperC.times 7560)).plus (h.upperD.times 4200)
  exact lo.clash hi (by decide +kernel)

private theorem case11244347 (ha : Applies ⟨1,1,2,4,4,3,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,6,8,28,28,6,28,22⟩ (by decide +kernel)).times 556
  have a1 := (ha.lower ⟨7,7,8,28,28,6,27,22⟩ (by decide +kernel)).times 222
  have a2 := (ha.lower ⟨7,6,8,28,28,9,25,25⟩ (by decide +kernel)).times 222
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 47040).plus (h.base.p3.times 326760)
  exact lo.clash hi (by decide +kernel)

private theorem case11244356 (ha : Applies ⟨1,1,2,4,4,3,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,28,8,25,26⟩ (by decide +kernel)).times 302
  have a1 := (ha.lower ⟨8,7,8,28,28,7,25,25⟩ (by decide +kernel)).times 698
  have lo := (a0).plus (a1)
  have hi := ((h.base.p2.times 42000).plus (h.base.p3.times 399840)).plus (h.base.p4.times 131040)
  exact lo.clash hi (by decide +kernel)

private theorem case11244365 (ha : Applies ⟨1,1,2,4,4,3,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,28,8,26,25⟩ (by decide +kernel)).times 302
  have a1 := (ha.lower ⟨8,7,8,28,28,7,25,25⟩ (by decide +kernel)).times 698
  have lo := (a0).plus (a1)
  have hi := ((h.base.p2.times 42000).plus (h.base.p3.times 399840)).plus (h.base.p4.times 131040)
  exact lo.clash hi (by decide +kernel)

private theorem case11244374 (ha : Applies ⟨1,1,2,4,4,3,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,28,9,25,24⟩ (by decide +kernel)).times 222
  have a1 := (ha.lower ⟨7,6,8,28,28,6,22,28⟩ (by decide +kernel)).times 778
  have lo := (a0).plus (a1)
  have hi := (h.base.p2.times 47040).plus (h.base.p3.times 326760)
  exact lo.clash hi (by decide +kernel)

private theorem case11244446 (ha : Applies ⟨1,1,2,4,4,4,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,28,6,24,24⟩ (by decide +kernel)).times 20
  have a1 := (ha.lower ⟨8,7,7,28,28,8,24,24⟩ (by decide +kernel)).times 67
  have a2 := (ha.lower ⟨7,8,7,28,28,8,24,24⟩ (by decide +kernel)).times 13
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 1680).plus (h.base.p3.times 91560)).plus (h.upperA.times 12600)).plus (h.upperB.times 28560)).plus (h.upperC.times 33600)).plus (h.upperD.times 21840)
  exact lo.clash hi (by decide +kernel)

private theorem case11244455 (ha : Applies ⟨1,1,2,4,4,4,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,28,7,25,25⟩ (by decide +kernel)).times 43
  have a1 := (ha.lower ⟨7,7,6,28,28,8,26,25⟩ (by decide +kernel)).times 24
  have a2 := (ha.lower ⟨8,7,6,28,28,7,25,25⟩ (by decide +kernel)).times 33
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 1680).plus (h.base.p3.times 87360)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 15960)
  exact lo.clash hi (by decide +kernel)

private theorem case11244464 (ha : Applies ⟨1,1,2,4,4,4,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,28,6,24,24⟩ (by decide +kernel)).times 20
  have a1 := (ha.lower ⟨8,7,7,28,28,8,24,24⟩ (by decide +kernel)).times 67
  have a2 := (ha.lower ⟨7,8,7,28,28,8,24,24⟩ (by decide +kernel)).times 13
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 1680).plus (h.base.p3.times 91560)).plus (h.upperA.times 12600)).plus (h.upperB.times 28560)).plus (h.upperC.times 33600)).plus (h.upperD.times 21840)
  exact lo.clash hi (by decide +kernel)

private theorem case11244545 (ha : Applies ⟨1,1,2,4,4,5,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,27,10,24,25⟩ (by decide +kernel)).times 22
  have a1 := (ha.lower ⟨7,7,8,28,26,10,24,25⟩ (by decide +kernel)).times 71
  have a2 := (ha.lower ⟨8,7,6,28,26,10,24,25⟩ (by decide +kernel)).times 7
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 3360).plus (h.base.p3.times 66360)
  exact lo.clash hi (by decide +kernel)

private theorem case11244554 (ha : Applies ⟨1,1,2,4,4,5,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,27,10,25,24⟩ (by decide +kernel)).times 22
  have a1 := (ha.lower ⟨7,7,8,28,26,10,25,24⟩ (by decide +kernel)).times 71
  have a2 := (ha.lower ⟨8,7,6,28,26,10,25,24⟩ (by decide +kernel)).times 7
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 3360).plus (h.base.p3.times 66360)
  exact lo.clash hi (by decide +kernel)

private theorem case11244644 (ha : Applies ⟨1,1,2,4,4,6,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,6,28,26,10,24,24⟩ (by decide +kernel)).times 8
  have a1 := (ha.lower ⟨8,7,6,28,26,6,24,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := ((h.base.p3.times 10920).plus (h.upperA.times 1120)).plus (h.upperD.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11245148 (ha : Applies ⟨1,1,2,4,5,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,8,28,25,6,28,24⟩ (by decide +kernel)).times 71
  have a1 := (ha.lower ⟨7,9,8,28,26,6,27,24⟩ (by decide +kernel)).times 29
  have lo := (a0).plus (a1)
  have hi := ((h.base.p0.times 15960).plus (h.rowB.times 8400)).plus (h.rowD.times 72240)
  exact lo.clash hi (by decide +kernel)

private theorem case11245346 (ha : Applies ⟨1,1,2,4,5,3,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,25,8,28,26⟩ (by decide +kernel)).times 302
  have a1 := (ha.lower ⟨8,7,8,28,25,7,28,25⟩ (by decide +kernel)).times 698
  have lo := (a0).plus (a1)
  have hi := ((h.base.p2.times 42000).plus (h.base.p3.times 399840)).plus (h.base.p4.times 131040)
  exact lo.clash hi (by decide +kernel)

private theorem case11245364 (ha : Applies ⟨1,1,2,4,5,3,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,25,8,26,28⟩ (by decide +kernel)).times 302
  have a1 := (ha.lower ⟨8,7,8,28,25,7,25,28⟩ (by decide +kernel)).times 698
  have lo := (a0).plus (a1)
  have hi := ((h.base.p2.times 42000).plus (h.base.p3.times 399840)).plus (h.base.p4.times 131040)
  exact lo.clash hi (by decide +kernel)

private theorem case11245445 (ha : Applies ⟨1,1,2,4,5,4,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,25,7,28,25⟩ (by decide +kernel)).times 43
  have a1 := (ha.lower ⟨7,7,6,28,26,8,28,25⟩ (by decide +kernel)).times 24
  have a2 := (ha.lower ⟨8,7,6,28,25,7,28,25⟩ (by decide +kernel)).times 33
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 1680).plus (h.base.p3.times 87360)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 15960)
  exact lo.clash hi (by decide +kernel)

private theorem case11245454 (ha : Applies ⟨1,1,2,4,5,4,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,25,7,25,28⟩ (by decide +kernel)).times 43
  have a1 := (ha.lower ⟨7,7,6,28,26,8,25,28⟩ (by decide +kernel)).times 24
  have a2 := (ha.lower ⟨8,7,6,28,25,7,25,28⟩ (by decide +kernel)).times 33
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (((((h.base.p2.times 1680).plus (h.base.p3.times 87360)).plus (h.upperA.times 9240)).plus (h.upperB.times 21840)).plus (h.upperC.times 26040)).plus (h.upperD.times 15960)
  exact lo.clash hi (by decide +kernel)

private theorem case11245544 (ha : Applies ⟨1,1,2,4,5,5,4,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,25,10,27,24⟩ (by decide +kernel)).times 22
  have a1 := (ha.lower ⟨7,7,8,28,25,10,26,24⟩ (by decide +kernel)).times 71
  have a2 := (ha.lower ⟨8,7,6,28,25,10,26,24⟩ (by decide +kernel)).times 7
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.base.p2.times 3360).plus (h.base.p3.times 66360)
  exact lo.clash hi (by decide +kernel)

private theorem case11344148 (ha : Applies ⟨1,1,3,4,4,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,9,28,28,5,25,24⟩ (by decide +kernel)).times 8
  have a1 := (ha.lower ⟨8,8,9,28,27,6,24,24⟩ (by decide +kernel)).times 2
  have lo := ((a0).plus (a1)).plus (h.lowerD.times 3360)
  have hi := (((((h.base.p4.times 840).plus (h.rowD.times 6720)).plus (h.upperA.times 1680)).plus (h.upperB.times 2520)).plus (h.upperC.times 2520)).plus (h.upperD.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11344157 (ha : Applies ⟨1,1,3,4,4,1,5,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,9,28,28,5,26,25⟩ (by decide +kernel)).times 576
  have a1 := (ha.lower ⟨7,8,9,28,28,6,25,25⟩ (by decide +kernel)).times 424
  have lo := (((a0).plus (a1)).plus (h.lowerD.times 367920)).plus (h.lower87.times 4200)
  have hi := ((((h.rowD.times 782040).plus (h.upperA.times 2520)).plus (h.upperB.times 5040)).plus (h.upperC.times 5880)).plus (h.upperD.times 3360)
  exact lo.clash hi (by decide +kernel)

def group26B : List Rows :=
  [⟨1,1,1,4,5,5,4,5⟩,
   ⟨1,1,1,4,5,5,5,4⟩,
   ⟨1,1,1,4,5,6,4,4⟩,
   ⟨1,1,2,4,4,1,5,8⟩,
   ⟨1,1,2,4,4,2,4,8⟩,
   ⟨1,1,2,4,4,3,4,7⟩,
   ⟨1,1,2,4,4,3,5,6⟩,
   ⟨1,1,2,4,4,3,6,5⟩,
   ⟨1,1,2,4,4,3,7,4⟩,
   ⟨1,1,2,4,4,4,4,6⟩,
   ⟨1,1,2,4,4,4,5,5⟩,
   ⟨1,1,2,4,4,4,6,4⟩,
   ⟨1,1,2,4,4,5,4,5⟩,
   ⟨1,1,2,4,4,5,5,4⟩,
   ⟨1,1,2,4,4,6,4,4⟩,
   ⟨1,1,2,4,5,1,4,8⟩,
   ⟨1,1,2,4,5,3,4,6⟩,
   ⟨1,1,2,4,5,3,6,4⟩,
   ⟨1,1,2,4,5,4,4,5⟩,
   ⟨1,1,2,4,5,4,5,4⟩,
   ⟨1,1,2,4,5,5,4,4⟩,
   ⟨1,1,3,4,4,1,4,8⟩,
   ⟨1,1,3,4,4,1,5,7⟩]

theorem exclude26B : ∀ s ∈ group26B, ¬ Applies s x := by
  simp only [group26B,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case11145545 h,
    case11145554 h,
    case11145644 h,
    case11244158 h,
    case11244248 h,
    case11244347 h,
    case11244356 h,
    case11244365 h,
    case11244374 h,
    case11244446 h,
    case11244455 h,
    case11244464 h,
    case11244545 h,
    case11244554 h,
    case11244644 h,
    case11245148 h,
    case11245346 h,
    case11245364 h,
    case11245445 h,
    case11245454 h,
    case11245544 h,
    case11344148 h,
    case11344157 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
