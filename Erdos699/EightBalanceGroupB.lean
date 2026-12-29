module

public import Erdos699.EightBalanceLines

/-! # Balanced row bounds for 21 count vectors in group B -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {x : Quad} (h : Bounds x)
include h

private theorem case11145364 (ha : Applies ⟨1,1,1,4,5,3,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,6,28,25,9,25,27⟩ (by decide +kernel)).times 292
  have a1 := (ha.lower ⟨9,7,6,28,26,8,24,26⟩ (by decide +kernel)).times 4
  have a2 := (ha.lower ⟨9,6,6,28,26,8,24,27⟩ (by decide +kernel)).times 302
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p2.times 38640).plus (h.p5.times 160440)
  exact lo.clash hi (by decide +kernel)

private theorem case11244148 (ha : Applies ⟨1,1,2,4,4,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,9,28,28,5,24,24⟩ (by decide +kernel)).times 8
  have a1 := (ha.lower ⟨7,8,9,28,28,5,24,24⟩ (by decide +kernel)).times 15
  have a2 := (ha.lower ⟨8,7,10,28,28,4,24,24⟩ (by decide +kernel)).times 6
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p1.times 56280).plus (h.p4.times 4200)
  exact lo.clash hi (by decide +kernel)

private theorem case11244157 (ha : Applies ⟨1,1,2,4,4,1,5,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,10,28,26,5,25,27⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨7,8,10,28,26,5,25,27⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := h.p1.times 4200
  exact lo.clash hi (by decide +kernel)

private theorem case11244166 (ha : Applies ⟨1,1,2,4,4,1,6,6⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,10,28,27,6,24,24⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨8,8,11,28,27,5,24,24⟩ (by decide +kernel)).times 2
  have lo := (a0).plus (a1)
  have hi := h.p1.times 6720
  exact lo.clash hi (by decide +kernel)

private theorem case11244175 (ha : Applies ⟨1,1,2,4,4,1,7,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,10,28,26,5,27,25⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨7,8,10,28,26,5,27,25⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := h.p1.times 4200
  exact lo.clash hi (by decide +kernel)

private theorem case11244247 (ha : Applies ⟨1,1,2,4,4,2,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,26,8,24,28⟩ (by decide +kernel)).times 508
  have a1 := (ha.lower ⟨7,6,8,28,27,8,24,28⟩ (by decide +kernel)).times 91
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 779520).plus (h.p2.times 5880)).plus (h.p4.times 137760)
  exact lo.clash hi (by decide +kernel)

private theorem case11244256 (ha : Applies ⟨1,1,2,4,4,2,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,28,8,25,25⟩ (by decide +kernel)).times 5502
  have a1 := (ha.lower ⟨8,6,8,28,27,8,26,25⟩ (by decide +kernel)).times 497
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 7605360).plus (h.p2.times 60480)).plus (h.p4.times 1491840)
  exact lo.clash hi (by decide +kernel)

private theorem case11244265 (ha : Applies ⟨1,1,2,4,4,2,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,28,8,25,25⟩ (by decide +kernel)).times 5502
  have a1 := (ha.lower ⟨8,6,8,28,27,8,25,26⟩ (by decide +kernel)).times 497
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 7605360).plus (h.p2.times 60480)).plus (h.p4.times 1491840)
  exact lo.clash hi (by decide +kernel)

private theorem case11244274 (ha : Applies ⟨1,1,2,4,4,2,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,26,8,28,24⟩ (by decide +kernel)).times 508
  have a1 := (ha.lower ⟨7,6,8,28,27,8,28,24⟩ (by decide +kernel)).times 91
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 779520).plus (h.p2.times 5880)).plus (h.p4.times 137760)
  exact lo.clash hi (by decide +kernel)

private theorem case11245147 (ha : Applies ⟨1,1,2,4,5,1,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,10,28,25,5,26,27⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨8,7,10,28,25,5,26,27⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := h.p1.times 4200
  exact lo.clash hi (by decide +kernel)

private theorem case11245174 (ha : Applies ⟨1,1,2,4,5,1,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,7,10,28,25,5,27,26⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨7,8,10,28,25,5,27,26⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := h.p1.times 4200
  exact lo.clash hi (by decide +kernel)

private theorem case11245246 (ha : Applies ⟨1,1,2,4,5,2,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,7,8,28,25,8,28,25⟩ (by decide +kernel)).times 5502
  have a1 := (ha.lower ⟨8,6,8,28,26,8,27,25⟩ (by decide +kernel)).times 497
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 7605360).plus (h.p2.times 60480)).plus (h.p4.times 1491840)
  exact lo.clash hi (by decide +kernel)

private theorem case11245264 (ha : Applies ⟨1,1,2,4,5,2,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,6,8,28,26,8,25,27⟩ (by decide +kernel)).times 497
  have a1 := (ha.lower ⟨7,7,8,28,25,8,25,28⟩ (by decide +kernel)).times 5502
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 7605360).plus (h.p2.times 60480)).plus (h.p4.times 1491840)
  exact lo.clash hi (by decide +kernel)

private theorem case11344147 (ha : Applies ⟨1,1,3,4,4,1,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,9,28,26,4,24,27⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p1.times 840).plus (h.p4.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11344156 (ha : Applies ⟨1,1,3,4,4,1,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,10,28,28,4,25,25⟩ (by decide +kernel)).times 60
  have a1 := (ha.lower ⟨8,7,10,28,28,5,25,24⟩ (by decide +kernel)).times 5
  have a2 := (ha.lower ⟨8,7,10,28,28,4,25,25⟩ (by decide +kernel)).times 54
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p1.times 132720).plus (h.p4.times 72240)
  exact lo.clash hi (by decide +kernel)

private theorem case11344165 (ha : Applies ⟨1,1,3,4,4,1,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,10,28,28,4,25,25⟩ (by decide +kernel)).times 60
  have a1 := (ha.lower ⟨8,7,10,28,28,5,24,25⟩ (by decide +kernel)).times 5
  have a2 := (ha.lower ⟨8,7,10,28,28,4,25,25⟩ (by decide +kernel)).times 54
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p1.times 132720).plus (h.p4.times 72240)
  exact lo.clash hi (by decide +kernel)

private theorem case11344174 (ha : Applies ⟨1,1,3,4,4,1,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,9,28,26,4,27,24⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p1.times 840).plus (h.p4.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case11345146 (ha : Applies ⟨1,1,3,4,5,1,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,10,28,25,4,28,25⟩ (by decide +kernel)).times 60
  have a1 := (ha.lower ⟨8,7,10,28,25,5,28,24⟩ (by decide +kernel)).times 5
  have a2 := (ha.lower ⟨8,7,10,28,25,4,28,25⟩ (by decide +kernel)).times 54
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p1.times 132720).plus (h.p4.times 72240)
  exact lo.clash hi (by decide +kernel)

private theorem case11345155 (ha : Applies ⟨1,1,3,4,5,1,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨8,8,9,28,28,5,25,25⟩ (by decide +kernel)).times 2062
  have a1 := (ha.lower ⟨9,8,11,28,26,4,25,25⟩ (by decide +kernel)).times 1968
  have a2 := (ha.lower ⟨8,9,11,28,26,4,25,25⟩ (by decide +kernel)).times 1968
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p1.times 6378960).plus (h.p4.times 4567920)
  exact lo.clash hi (by decide +kernel)

private theorem case11345164 (ha : Applies ⟨1,1,3,4,5,1,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,10,28,25,4,25,28⟩ (by decide +kernel)).times 60
  have a1 := (ha.lower ⟨8,7,10,28,25,5,24,28⟩ (by decide +kernel)).times 5
  have a2 := (ha.lower ⟨8,7,10,28,25,4,25,28⟩ (by decide +kernel)).times 54
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p1.times 132720).plus (h.p4.times 72240)
  exact lo.clash hi (by decide +kernel)

private theorem case12144148 (ha : Applies ⟨1,2,1,4,4,1,4,8⟩ x) : False := by
  have a0 := (ha.lower ⟨7,11,7,28,27,5,24,25⟩ (by decide +kernel)).times 2
  have lo := a0
  have hi := (h.p0.times 7560).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

def groupB : List Rows :=
  [⟨1,1,1,4,5,3,6,4⟩,
   ⟨1,1,2,4,4,1,4,8⟩,
   ⟨1,1,2,4,4,1,5,7⟩,
   ⟨1,1,2,4,4,1,6,6⟩,
   ⟨1,1,2,4,4,1,7,5⟩,
   ⟨1,1,2,4,4,2,4,7⟩,
   ⟨1,1,2,4,4,2,5,6⟩,
   ⟨1,1,2,4,4,2,6,5⟩,
   ⟨1,1,2,4,4,2,7,4⟩,
   ⟨1,1,2,4,5,1,4,7⟩,
   ⟨1,1,2,4,5,1,7,4⟩,
   ⟨1,1,2,4,5,2,4,6⟩,
   ⟨1,1,2,4,5,2,6,4⟩,
   ⟨1,1,3,4,4,1,4,7⟩,
   ⟨1,1,3,4,4,1,5,6⟩,
   ⟨1,1,3,4,4,1,6,5⟩,
   ⟨1,1,3,4,4,1,7,4⟩,
   ⟨1,1,3,4,5,1,4,6⟩,
   ⟨1,1,3,4,5,1,5,5⟩,
   ⟨1,1,3,4,5,1,6,4⟩,
   ⟨1,2,1,4,4,1,4,8⟩]

theorem excludeB : ∀ s ∈ groupB, ¬ Applies s x := by
  simp only [groupB,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case11145364 h,
    case11244148 h,
    case11244157 h,
    case11244166 h,
    case11244175 h,
    case11244247 h,
    case11244256 h,
    case11244265 h,
    case11244274 h,
    case11245147 h,
    case11245174 h,
    case11245246 h,
    case11245264 h,
    case11344147 h,
    case11344156 h,
    case11344165 h,
    case11344174 h,
    case11345146 h,
    case11345155 h,
    case11345164 h,
    case12144148 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
