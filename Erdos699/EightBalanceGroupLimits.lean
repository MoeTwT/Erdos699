module

public import Erdos699.EightBalanceLines

/-! # Balanced row bounds for 11 count vectors using the arithmetic trees -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

private theorem case11245156 (ha : Applies ⟨1,1,2,4,5,1,5,6⟩ (levels n)) : False := by
  have lo := ha.lower ⟨8,9,8,28,26,6,25,26⟩ (by decide +kernel)
  exact PeakBoundary.exclude11245156 hij hj hbad hr
    (lo.reduce ⟨6,9,8,4⟩ 19409379 840 (by decide +kernel))

private theorem case11245165 (ha : Applies ⟨1,1,2,4,5,1,6,5⟩ (levels n)) : False := by
  have lo := ha.lower ⟨8,9,8,28,26,6,26,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude11245165 hij hj hbad hr
    (lo.reduce ⟨6,9,8,4⟩ 19408046 840 (by decide +kernel))

private theorem case11245255 (ha : Applies ⟨1,1,2,4,5,2,5,5⟩ (levels n)) : False := by
  have lo := ha.lower ⟨8,8,9,28,26,8,25,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude11245255 hij hj hbad hr
    (lo.reduce ⟨8,16,16,9⟩ 35184794 420 (by decide +kernel))

private theorem case12145156 (ha : Applies ⟨1,2,1,4,5,1,5,6⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,8,28,26,7,25,28⟩ (by decide +kernel)
  exact PeakBoundary.exclude12145156 hij hj hbad hr
    (lo.reduce ⟨7,4,7,8⟩ 18725386 840 (by decide +kernel))

private theorem case12145165 (ha : Applies ⟨1,2,1,4,5,1,6,5⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,8,28,26,7,28,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude12145165 hij hj hbad hr
    (lo.reduce ⟨7,4,7,8⟩ 18724719 840 (by decide +kernel))

private theorem case12244156 (ha : Applies ⟨1,2,2,4,4,1,5,6⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,8,28,28,7,25,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude12244156 hij hj hbad hr
    (lo.reduce ⟨7,4,7,4⟩ 16037413 840 (by decide +kernel))

private theorem case12244165 (ha : Applies ⟨1,2,2,4,4,1,6,5⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,8,28,28,7,25,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude12244165 hij hj hbad hr
    (lo.reduce ⟨7,4,7,4⟩ 16035746 840 (by decide +kernel))

private theorem case12245146 (ha : Applies ⟨1,2,2,4,5,1,4,6⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,8,28,25,7,28,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude12245146 hij hj hbad hr
    (lo.reduce ⟨7,4,7,4⟩ 16029413 840 (by decide +kernel))

private theorem case12245164 (ha : Applies ⟨1,2,2,4,5,1,6,4⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,8,28,25,7,25,28⟩ (by decide +kernel)
  exact PeakBoundary.exclude12245164 hij hj hbad hr
    (lo.reduce ⟨7,4,7,4⟩ 16023746 840 (by decide +kernel))

private theorem case12345145 (ha : Applies ⟨1,2,3,4,5,1,4,5⟩ (levels n)) : False := by
  have lo := ha.lower ⟨6,9,7,28,25,7,28,25⟩ (by decide +kernel)
  exact PeakBoundary.exclude12345145 hij hj hbad hr
    (lo.reduce ⟨42,27,36,14⟩ 88144554 140 (by decide +kernel))

private theorem case12345154 (ha : Applies ⟨1,2,3,4,5,1,5,4⟩ (levels n)) : False := by
  have lo := ha.lower ⟨7,8,9,28,26,6,25,27⟩ (by decide +kernel)
  exact PeakBoundary.exclude12345154 hij hj hbad hr
    (lo.reduce ⟨6,4,7,3⟩ 14815425 840 (by decide +kernel))

def groupLimits : List Rows :=
  [⟨1,1,2,4,5,1,5,6⟩,
   ⟨1,1,2,4,5,1,6,5⟩,
   ⟨1,1,2,4,5,2,5,5⟩,
   ⟨1,2,1,4,5,1,5,6⟩,
   ⟨1,2,1,4,5,1,6,5⟩,
   ⟨1,2,2,4,4,1,5,6⟩,
   ⟨1,2,2,4,4,1,6,5⟩,
   ⟨1,2,2,4,5,1,4,6⟩,
   ⟨1,2,2,4,5,1,6,4⟩,
   ⟨1,2,3,4,5,1,4,5⟩,
   ⟨1,2,3,4,5,1,5,4⟩]

theorem excludeLimits : ∀ s ∈ groupLimits, ¬ Applies s (levels n) := by
  simp only [groupLimits,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨case11245156 hij hj hbad hr,
    case11245165 hij hj hbad hr,
    case11245255 hij hj hbad hr,
    case12145156 hij hj hbad hr,
    case12145165 hij hj hbad hr,
    case12244156 hij hj hbad hr,
    case12244165 hij hj hbad hr,
    case12245146 hij hj hbad hr,
    case12245164 hij hj hbad hr,
    case12345145 hij hj hbad hr,
    case12345154 hij hj hbad hr,fun _ => trivial⟩

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
