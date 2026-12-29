module

public import Erdos699.EightBalanceLines

/-! # Balanced row bounds for 21 count vectors in group C -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {x : Quad} (h : Bounds x)
include h

private theorem case12144157 (ha : Applies ⟨1,2,1,4,4,1,5,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,11,7,28,28,5,25,24⟩ (by decide +kernel)).times 2
  have lo := a0
  have hi := (h.p0.times 7560).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12144166 (ha : Applies ⟨1,2,1,4,4,1,6,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,10,7,28,28,5,27,24⟩ (by decide +kernel)).times 1
  have a1 := (ha.lower ⟨7,12,7,28,27,5,26,24⟩ (by decide +kernel)).times 1
  have lo := (a0).plus (a1)
  have hi := (h.p0.times 7560).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12144175 (ha : Applies ⟨1,2,1,4,4,1,7,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,11,7,28,28,5,24,25⟩ (by decide +kernel)).times 2
  have lo := a0
  have hi := (h.p0.times 7560).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12144247 (ha : Applies ⟨1,2,1,4,4,2,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,7,28,28,6,26,23⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p0.times 1680).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12144256 (ha : Applies ⟨1,2,1,4,4,2,5,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,28,6,25,25⟩ (by decide +kernel)).times 12
  have a1 := (ha.lower ⟨8,8,7,28,28,6,25,25⟩ (by decide +kernel)).times 6
  have a2 := (ha.lower ⟨8,9,7,28,28,6,25,24⟩ (by decide +kernel)).times 6
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 37800).plus (h.p5.times 22680)
  exact lo.clash hi (by decide +kernel)

private theorem case12144265 (ha : Applies ⟨1,2,1,4,4,2,6,5⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,28,6,25,25⟩ (by decide +kernel)).times 12
  have a1 := (ha.lower ⟨8,8,7,28,28,6,25,25⟩ (by decide +kernel)).times 6
  have a2 := (ha.lower ⟨8,9,7,28,28,6,24,25⟩ (by decide +kernel)).times 6
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 37800).plus (h.p5.times 22680)
  exact lo.clash hi (by decide +kernel)

private theorem case12144274 (ha : Applies ⟨1,2,1,4,4,2,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,7,28,28,6,23,26⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := (h.p0.times 1680).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12145147 (ha : Applies ⟨1,2,1,4,5,1,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨7,11,7,28,25,5,28,24⟩ (by decide +kernel)).times 2
  have lo := a0
  have hi := (h.p0.times 7560).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12145174 (ha : Applies ⟨1,2,1,4,5,1,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,11,7,28,25,5,24,28⟩ (by decide +kernel)).times 2
  have lo := a0
  have hi := (h.p0.times 7560).plus (h.p5.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12145246 (ha : Applies ⟨1,2,1,4,5,2,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,25,6,28,25⟩ (by decide +kernel)).times 12
  have a1 := (ha.lower ⟨8,8,7,28,25,6,28,25⟩ (by decide +kernel)).times 6
  have a2 := (ha.lower ⟨8,9,7,28,25,6,28,24⟩ (by decide +kernel)).times 6
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 37800).plus (h.p5.times 22680)
  exact lo.clash hi (by decide +kernel)

private theorem case12145264 (ha : Applies ⟨1,2,1,4,5,2,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨7,8,8,28,25,6,25,28⟩ (by decide +kernel)).times 12
  have a1 := (ha.lower ⟨8,8,7,28,25,6,25,28⟩ (by decide +kernel)).times 6
  have a2 := (ha.lower ⟨8,9,7,28,25,6,24,28⟩ (by decide +kernel)).times 6
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 37800).plus (h.p5.times 22680)
  exact lo.clash hi (by decide +kernel)

private theorem case12244147 (ha : Applies ⟨1,2,2,4,4,1,4,7⟩ x) : False := by
  have a0 := (ha.lower ⟨5,10,10,28,28,5,24,26⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := h.p0.times 4200
  exact lo.clash hi (by decide +kernel)

private theorem case12244174 (ha : Applies ⟨1,2,2,4,4,1,7,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,10,10,28,28,5,26,24⟩ (by decide +kernel)).times 1
  have lo := a0
  have hi := h.p0.times 4200
  exact lo.clash hi (by decide +kernel)

private theorem case12244246 (ha : Applies ⟨1,2,2,4,4,2,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨6,9,8,28,28,6,26,24⟩ (by decide +kernel)).times 368
  have a1 := (ha.lower ⟨5,10,8,28,28,4,27,24⟩ (by decide +kernel)).times 231
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 407400).plus (h.p2.times 12600)).plus (h.p5.times 97440)
  exact lo.clash hi (by decide +kernel)

private theorem case12244255 (ha : Applies ⟨1,2,2,4,4,2,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨6,10,8,28,28,5,26,25⟩ (by decide +kernel)).times 5507
  have a1 := (ha.lower ⟨5,10,8,28,28,5,27,25⟩ (by decide +kernel)).times 492
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 2416680).plus (h.p2.times 220080)).plus (h.p5.times 517440)
  exact lo.clash hi (by decide +kernel)

private theorem case12244264 (ha : Applies ⟨1,2,2,4,4,2,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨6,9,8,28,28,6,24,26⟩ (by decide +kernel)).times 368
  have a1 := (ha.lower ⟨5,10,8,28,28,4,24,27⟩ (by decide +kernel)).times 231
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 407400).plus (h.p2.times 12600)).plus (h.p5.times 97440)
  exact lo.clash hi (by decide +kernel)

private theorem case12245245 (ha : Applies ⟨1,2,2,4,5,2,4,5⟩ x) : False := by
  have a0 := (ha.lower ⟨6,10,8,28,26,5,28,25⟩ (by decide +kernel)).times 5507
  have a1 := (ha.lower ⟨5,10,8,28,27,5,28,25⟩ (by decide +kernel)).times 492
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 2416680).plus (h.p2.times 220080)).plus (h.p5.times 517440)
  exact lo.clash hi (by decide +kernel)

private theorem case12245254 (ha : Applies ⟨1,2,2,4,5,2,5,4⟩ x) : False := by
  have a0 := (ha.lower ⟨6,10,8,28,26,5,25,28⟩ (by decide +kernel)).times 5507
  have a1 := (ha.lower ⟨5,10,8,28,27,5,25,28⟩ (by decide +kernel)).times 492
  have lo := (a0).plus (a1)
  have hi := ((h.p1.times 2416680).plus (h.p2.times 220080)).plus (h.p5.times 517440)
  exact lo.clash hi (by decide +kernel)

private theorem case12344146 (ha : Applies ⟨1,2,3,4,4,1,4,6⟩ x) : False := by
  have a0 := (ha.lower ⟨5,10,9,28,28,4,26,25⟩ (by decide +kernel)).times 54
  have a1 := (ha.lower ⟨5,9,9,28,28,3,28,24⟩ (by decide +kernel)).times 43
  have a2 := (ha.lower ⟨4,10,9,28,28,3,28,24⟩ (by decide +kernel)).times 21
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 257040).plus (h.p4.times 46200)
  exact lo.clash hi (by decide +kernel)

private theorem case12344155 (ha : Applies ⟨1,2,3,4,4,1,5,5⟩ x) : False := by
  have a0 := (ha.lower ⟨5,10,11,28,27,4,27,25⟩ (by decide +kernel)).times 3
  have lo := a0
  have hi := (h.p0.times 8400).plus (h.p4.times 840)
  exact lo.clash hi (by decide +kernel)

private theorem case12344164 (ha : Applies ⟨1,2,3,4,4,1,6,4⟩ x) : False := by
  have a0 := (ha.lower ⟨5,10,9,28,28,4,25,26⟩ (by decide +kernel)).times 272
  have a1 := (ha.lower ⟨5,9,9,28,28,3,24,28⟩ (by decide +kernel)).times 218
  have a2 := (ha.lower ⟨4,10,9,28,28,3,24,28⟩ (by decide +kernel)).times 109
  have lo := ((a0).plus (a1)).plus (a2)
  have hi := (h.p0.times 1283520).plus (h.p4.times 229320)
  exact lo.clash hi (by decide +kernel)

def groupC : List Rows :=
  [⟨1,2,1,4,4,1,5,7⟩,
   ⟨1,2,1,4,4,1,6,6⟩,
   ⟨1,2,1,4,4,1,7,5⟩,
   ⟨1,2,1,4,4,2,4,7⟩,
   ⟨1,2,1,4,4,2,5,6⟩,
   ⟨1,2,1,4,4,2,6,5⟩,
   ⟨1,2,1,4,4,2,7,4⟩,
   ⟨1,2,1,4,5,1,4,7⟩,
   ⟨1,2,1,4,5,1,7,4⟩,
   ⟨1,2,1,4,5,2,4,6⟩,
   ⟨1,2,1,4,5,2,6,4⟩,
   ⟨1,2,2,4,4,1,4,7⟩,
   ⟨1,2,2,4,4,1,7,4⟩,
   ⟨1,2,2,4,4,2,4,6⟩,
   ⟨1,2,2,4,4,2,5,5⟩,
   ⟨1,2,2,4,4,2,6,4⟩,
   ⟨1,2,2,4,5,2,4,5⟩,
   ⟨1,2,2,4,5,2,5,4⟩,
   ⟨1,2,3,4,4,1,4,6⟩,
   ⟨1,2,3,4,4,1,5,5⟩,
   ⟨1,2,3,4,4,1,6,4⟩]

theorem excludeC : ∀ s ∈ groupC, ¬ Applies s x := by
  simp only [groupC,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case12144157 h,
    case12144166 h,
    case12144175 h,
    case12144247 h,
    case12144256 h,
    case12144265 h,
    case12144274 h,
    case12145147 h,
    case12145174 h,
    case12145246 h,
    case12145264 h,
    case12244147 h,
    case12244174 h,
    case12244246 h,
    case12244255 h,
    case12244264 h,
    case12245245 h,
    case12245254 h,
    case12344146 h,
    case12344155 h,
    case12344164 h,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
