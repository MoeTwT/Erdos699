module

public import Erdos699.EightBalanceLines

/-! # Balanced row bounds for 21 count vectors in group A -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {x : Quad} (h : Bounds x)
include h

private theorem case11144158 (ha : Applies ⟨1,1,1,4,4,1,5,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,7,28,27,7,25,24⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨7,8,7,28,27,7,25,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (h.p0.times 10080).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11144167 (ha : Applies ⟨1,1,1,4,4,1,6,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,26,7,24,26⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p0.times 4200).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11144176 (ha : Applies ⟨1,1,1,4,4,1,7,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,26,7,26,24⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p0.times 4200).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11144248 (ha : Applies ⟨1,1,1,4,4,2,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,28,6,25,24⟩ (by decide +kernel)).times 295
  have a1 := (ha.lower ⟨9,7,6,28,26,8,24,25⟩ (by decide +kernel)).times 304
  have lo := (a0).plus (a1)
  have hi := ((h.p0.times 430080).plus (h.p2.times 38640)).plus (h.p5.times 74760)
  exact lo.clash hi (by decide +kernel)

private theorem case11144257 (ha : Applies ⟨1,1,1,4,4,2,5,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,26,8,25,28⟩ (by decide +kernel)).times 97
  have a1 := (ha.lower ⟨9,7,6,28,27,8,25,24⟩ (by decide +kernel)).times 22
  have lo := (a0).plus (a1)
  have hi := ((h.p0.times 174720).plus (h.p2.times 6720)).plus (h.p5.times 9240)
  exact lo.clash hi (by decide +kernel)

private theorem case11144266 (ha : Applies ⟨1,1,1,4,4,2,6,6⟩ x) : False := by
  have a0 := (ha.lower ⟨9,8,5,28,28,8,24,24⟩ (by decide +kernel)).times 186
  have a1 := (ha.lower ⟨9,7,6,28,28,6,26,24⟩ (by decide +kernel)).times 116
  have a2 := (ha.lower ⟨8,7,6,28,28,7,27,24⟩ (by decide +kernel)).times 297
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 375480).plus (h.p2.times 43680)
  exact lo.clash hi (by decide +kernel)

private theorem case11144275 (ha : Applies ⟨1,1,1,4,4,2,7,5⟩ x) : False := by
  have a0 := (ha.lower ⟨9,7,6,28,27,8,24,25⟩ (by decide +kernel)).times 22
  have a1 := (ha.lower ⟨8,7,6,28,26,8,28,25⟩ (by decide +kernel)).times 97
  have lo := (a0).plus (a1)
  have hi := ((h.p0.times 174720).plus (h.p2.times 6720)).plus (h.p5.times 9240)
  exact lo.clash hi (by decide +kernel)

private theorem case11144347 (ha : Applies ⟨1,1,1,4,4,3,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,26,9,24,28⟩ (by decide +kernel)).times 44
  have a1 := (ha.lower ⟨8,7,6,28,25,9,24,28⟩ (by decide +kernel)).times 89
  have a2 := (ha.lower ⟨9,7,6,28,26,9,24,24⟩ (by decide +kernel)).times 465
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 42840).plus (h.p5.times 113400)
  exact lo.clash hi (by decide +kernel)

private theorem case11144356 (ha : Applies ⟨1,1,1,4,4,3,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,5,28,28,8,25,25⟩ (by decide +kernel)).times 40
  have a1 := (ha.lower ⟨8,7,6,28,27,9,25,25⟩ (by decide +kernel)).times 77
  have a2 := (ha.lower ⟨9,7,5,28,27,8,25,25⟩ (by decide +kernel)).times 2
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 8400).plus (h.p5.times 18480)
  exact lo.clash hi (by decide +kernel)

private theorem case11144365 (ha : Applies ⟨1,1,1,4,4,3,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨9,6,5,28,28,8,25,25⟩ (by decide +kernel)).times 40
  have a1 := (ha.lower ⟨8,7,6,28,27,9,25,25⟩ (by decide +kernel)).times 77
  have a2 := (ha.lower ⟨9,7,5,28,27,8,25,25⟩ (by decide +kernel)).times 2
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 8400).plus (h.p5.times 18480)
  exact lo.clash hi (by decide +kernel)

private theorem case11144374 (ha : Applies ⟨1,1,1,4,4,3,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,6,28,26,9,28,24⟩ (by decide +kernel)).times 44
  have a1 := (ha.lower ⟨8,7,6,28,25,9,28,24⟩ (by decide +kernel)).times 89
  have a2 := (ha.lower ⟨9,7,6,28,26,9,24,24⟩ (by decide +kernel)).times 465
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 42840).plus (h.p5.times 113400)
  exact lo.clash hi (by decide +kernel)

private theorem case11145148 (ha : Applies ⟨1,1,1,4,5,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,7,28,25,7,27,24⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨7,8,7,28,25,7,27,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (h.p0.times 10080).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11145157 (ha : Applies ⟨1,1,1,4,5,1,5,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,25,7,25,28⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p0.times 4200).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11145166 (ha : Applies ⟨1,1,1,4,5,1,6,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,27,8,25,24⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨8,8,8,28,27,7,25,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (h.p0.times 10920).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11145175 (ha : Applies ⟨1,1,1,4,5,1,7,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,7,28,25,7,28,25⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p0.times 4200).plus (h.p1.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11145247 (ha : Applies ⟨1,1,1,4,5,2,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,25,8,26,28⟩ (by decide +kernel)).times 97
  have a1 := (ha.lower ⟨9,7,6,28,25,8,27,24⟩ (by decide +kernel)).times 22
  have lo := (a0).plus (a1)
  have hi := ((h.p0.times 174720).plus (h.p2.times 6720)).plus (h.p5.times 9240)
  exact lo.clash hi (by decide +kernel)

private theorem case11145256 (ha : Applies ⟨1,1,1,4,5,2,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨9,7,6,28,29,8,25,24⟩ (by decide +kernel)).times 310
  have a1 := (ha.lower ⟨9,8,6,28,26,8,25,26⟩ (by decide +kernel)).times 4758
  have a2 := (ha.lower ⟨9,7,7,28,27,8,25,25⟩ (by decide +kernel)).times 931
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 5822880).plus (h.p2.times 435120)
  exact lo.clash hi (by decide +kernel)

private theorem case11145265 (ha : Applies ⟨1,1,1,4,5,2,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨9,7,6,28,29,8,24,25⟩ (by decide +kernel)).times 310
  have a1 := (ha.lower ⟨9,8,6,28,26,8,26,25⟩ (by decide +kernel)).times 4758
  have a2 := (ha.lower ⟨9,7,7,28,27,8,25,25⟩ (by decide +kernel)).times 931
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 5822880).plus (h.p2.times 435120)
  exact lo.clash hi (by decide +kernel)

private theorem case11145274 (ha : Applies ⟨1,1,1,4,5,2,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,25,8,28,26⟩ (by decide +kernel)).times 97
  have a1 := (ha.lower ⟨9,7,6,28,25,8,24,27⟩ (by decide +kernel)).times 22
  have lo := (a0).plus (a1)
  have hi := ((h.p0.times 174720).plus (h.p2.times 6720)).plus (h.p5.times 9240)
  exact lo.clash hi (by decide +kernel)

private theorem case11145346 (ha : Applies ⟨1,1,1,4,5,3,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,25,9,27,25⟩ (by decide +kernel)).times 292
  have a1 := (ha.lower ⟨9,7,6,28,26,8,26,24⟩ (by decide +kernel)).times 4
  have a2 := (ha.lower ⟨9,6,6,28,26,8,27,24⟩ (by decide +kernel)).times 302
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 38640).plus (h.p5.times 160440)
  exact lo.clash hi (by decide +kernel)

private theorem case11145355 (ha : Applies ⟨1,1,1,4,5,3,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,6,28,27,9,25,25⟩ (by decide +kernel)).times 231
  have a1 := (ha.lower ⟨9,7,6,27,28,9,25,25⟩ (by decide +kernel)).times 4844
  have a2 := (ha.lower ⟨9,7,7,28,25,10,25,25⟩ (by decide +kernel)).times 924
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 429240).plus (h.p5.times 1229760)
  exact lo.clash hi (by decide +kernel)

def groupA : List Rows :=
  [⟨1,1,1,4,4,1,5,8⟩,
   ⟨1,1,1,4,4,1,6,7⟩,
   ⟨1,1,1,4,4,1,7,6⟩,
   ⟨1,1,1,4,4,2,4,8⟩,
   ⟨1,1,1,4,4,2,5,7⟩,
   ⟨1,1,1,4,4,2,6,6⟩,
   ⟨1,1,1,4,4,2,7,5⟩,
   ⟨1,1,1,4,4,3,4,7⟩,
   ⟨1,1,1,4,4,3,5,6⟩,
   ⟨1,1,1,4,4,3,6,5⟩,
   ⟨1,1,1,4,4,3,7,4⟩,
   ⟨1,1,1,4,5,1,4,8⟩,
   ⟨1,1,1,4,5,1,5,7⟩,
   ⟨1,1,1,4,5,1,6,6⟩,
   ⟨1,1,1,4,5,1,7,5⟩,
   ⟨1,1,1,4,5,2,4,7⟩,
   ⟨1,1,1,4,5,2,5,6⟩,
   ⟨1,1,1,4,5,2,6,5⟩,
   ⟨1,1,1,4,5,2,7,4⟩,
   ⟨1,1,1,4,5,3,4,6⟩,
   ⟨1,1,1,4,5,3,5,5⟩]

theorem excludeA : ∀ s ∈ groupA, ¬ Applies s x := by
  simp only [groupA,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case11144158 h,
    case11144167 h,
    case11144176 h,
    case11144248 h,
    case11144257 h,
    case11144266 h,
    case11144275 h,
    case11144347 h,
    case11144356 h,
    case11144365 h,
    case11144374 h,
    case11145148 h,
    case11145157 h,
    case11145166 h,
    case11145175 h,
    case11145247 h,
    case11145256 h,
    case11145265 h,
    case11145274 h,
    case11145346 h,
    case11145355 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
