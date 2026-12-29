module

public import Erdos699.JetMoment
import all Erdos699.JetCeiling
import all Erdos699.JetMoment

/-!
# Degree bounds using parallel-line moments

The two profiles are tests on abstract depths. Every certificate bounds
all natural multiplicities satisfying its hypotheses. The tail beyond the
finite intervals follows from the quadratic genus inequality.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Moments

open Boundary
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem rangeweightsB63 : ProofAt weightsB 200 63 66 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 5 6 20 24801 247
      ![0,0,22,0,0,18,0,0,3,2,18,24] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 4 5 2 20746 170
          ![15,19,18,0,9,15,17,10,14,14,19,20] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 5 6 4 25253 239
          ![20,20,25,27,17,18,0,14,28,16,26,28] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 5 6 3 23626 262
          ![19,38,21,0,16,19,22,19,32,20,26,30] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 5 6 4 23653 261
          ![20,33,22,20,14,19,0,18,43,19,24,29] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 4 5 2 20746 170
          ![19,15,18,9,0,15,10,17,14,14,19,20] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 5 6 4 25253 239
          ![20,20,25,17,27,18,14,0,16,28,26,28] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 5 6 3 23626 262
          ![38,19,21,16,0,19,19,22,20,32,26,30] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 5 6 4 23653 261
          ![33,20,22,14,20,19,18,0,19,43,24,29] (by decide +kernel) (by decide +kernel)

private theorem rangeweightsB62 : ProofAt weightsB 200 62 62 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 5 6 20 23616 266
      ![2,2,23,0,0,16,0,0,3,3,26,31] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 4 5 3 19312 193
          ![17,23,16,0,15,13,22,14,17,17,18,21] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 67 81 50 319265 3470
          ![263,263,336,358,222,245,0,265,398,289,367,464] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 4 5 2 18672 202
          ![18,29,15,0,15,13,16,16,24,19,19,18] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 4 5 3 18218 209
          ![15,27,18,15,15,16,0,14,33,14,18,24] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 4 5 3 19312 193
          ![23,17,16,15,0,13,14,22,17,17,18,21] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 67 81 50 319265 3470
          ![263,263,336,222,358,245,265,0,289,398,367,464] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 4 5 2 18672 202
          ![29,18,15,15,0,13,16,16,19,24,19,18] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 4 5 3 18218 209
          ![27,15,18,15,15,16,14,0,14,33,18,24] (by decide +kernel) (by decide +kernel)

theorem weightsB_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, weightsB i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 61 := by
  have hd := ceilingB d m h he hl
  by_contra! hlo
  by_cases h63 : 63 ≤ d
  · exact rangeweightsB63 d m h63 (by omega) h he hl hm
  exact rangeweightsB62 d m hlo (by omega) h he hl hm

private theorem rangeweightsA81 : ProofAt weightsA 200 81 85 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 1 1 3 6895 37
      ![0,0,4,0,0,2,0,0,0,0,3,4] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 3 3 2 19873 120
          ![8,14,10,0,8,9,16,8,11,11,11,14] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 5 5 3 34661 182
          ![15,14,17,20,13,12,0,16,19,17,16,23] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 2 2 1 12862 84
          ![6,14,7,0,5,6,7,6,11,6,8,8] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 1 1 6117 46
          ![4,7,3,3,3,3,0,3,7,4,4,5] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 3 3 2 19873 120
          ![14,8,10,8,0,9,8,16,11,11,11,14] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 5 5 3 34661 182
          ![14,15,17,13,20,12,16,0,17,19,16,23] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 2 2 1 12862 84
          ![14,6,7,5,0,6,6,7,6,11,8,8] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 1 1 6117 46
          ![7,4,3,3,3,3,3,0,4,7,4,5] (by decide +kernel) (by decide +kernel)

private theorem rangeweightsA80 : ProofAt weightsA 200 80 80 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 1 1 3 6490 42
      ![0,0,4,0,0,4,0,0,0,0,5,5] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 2 2 1 13334 79
          ![6,10,7,0,5,5,10,7,7,7,7,8] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 48 49 29 314743 1892
          ![167,147,174,200,123,168,2,139,214,151,194,213] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 2 2 1 12548 88
          ![6,14,7,0,5,7,8,5,11,6,8,11] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 1 1 6115 46
          ![3,7,3,4,3,3,0,3,8,3,4,5] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 2 2 1 13334 79
          ![10,6,7,5,0,5,7,10,7,7,7,8] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 48 49 29 314743 1892
          ![147,167,174,123,200,168,139,2,151,214,194,213] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 2 2 1 12548 88
          ![14,6,7,5,0,7,5,8,6,11,8,11] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 1 1 6115 46
          ![7,3,3,3,4,3,3,0,3,8,4,5] (by decide +kernel) (by decide +kernel)

theorem weightsA_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 200 * d < ∑ i, weightsA i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 79 := by
  have hd := ceilingA d m h he hl
  by_contra! hlo
  by_cases h81 : 81 ≤ d
  · exact rangeweightsA81 d m h81 (by omega) h he hl hm
  exact rangeweightsA80 d m hlo (by omega) h he hl hm

end Erdos699.JetCover.Grid.Moments
