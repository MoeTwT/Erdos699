module

public import Erdos699.EightNeighborReal
public import Erdos699.EightFourArchLog
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified three-line estimate for poles 4374 and 4375

All logarithmic intervals are checked by directed integer rounding.
The tangent inequalities control every possible partition of the samples.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Real35First
open Real Finset FourPoint
open FourPoint.Arch (term grad Jp Vp log_bounds logTest)

set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

def q : Fin 3 → ℝ := ![1145707/512000, 10936007/1280000, 8751/1024]
def r : Fin 3 → ℝ := ![1145707/512000, 1007/1280000, 1/1024]
def s : Fin 3 → ℝ := ![3228293/512000, 1007/1280000, 1/1024]
def ρ : Fin 3 → ℝ := ![52140095469847/2808832000, 44281562897/20670675200000, 8859322199/4132730624000]
def A : Fin 3 → ℕ := ![1754, 2335, 2215]
def W : Fin 4 → ℕ := ![2619, 2973, 4408, 0]
def f : Fin 3 → ℝ := ![12073/20000, 7927/20000, 0]

def plan : LinePlan := ⟨q,r,s,ρ,A,W,154,60302,5747,4471238,1052⟩

private theorem decay (i : Fin 3) : Reserve.Available (q i) (r i) (s i) (scaledPole f35) W (A i) 154 := by
  fin_cases i
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f35]
    · norm_num [q,r,scaledPole,realPole,f35,W,A,Fin.sum_univ_four]
  · refine ⟨1,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f35]
    · norm_num [q,r,scaledPole,realPole,f35,W,A,Fin.sum_univ_four]
  · refine ⟨2,?_,by decide,?_⟩
    · norm_num [s,q,scaledPole,realPole,f35]
    · norm_num [q,r,scaledPole,realPole,f35,W,A,Fin.sum_univ_four]

def commonSlope : ℝ := 44009195/10000000
def offset : Fin 3 → ℝ := ![238987/250000000, 15869/125000000, 0]

private theorem line0 : intercept f35 plan f 0 ≤ offset 0 ∧ slopeAt f35 plan f 0 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 1145707 512000 80545254 80545260 by decide +kernel)
  have z1 := log_bounds (show logTest 3228293 512000 184138414 184138420 by decide +kernel)
  have z2 := log_bounds (show logTest 3229293 512000 184169385 184169391 by decide +kernel)
  have z3 := log_bounds (show logTest 52140095469847 2808832000 982892073 982892082 by decide +kernel)
  have z4 := log_bounds (show logTest 929621 100000000 (-467814852) (-467814846) by decide +kernel)
  have z5 := log_bounds (show logTest 34150379 100000000 (-107439654) (-107439647) by decide +kernel)
  have z6 := log_bounds (show logTest 16610379 50000000 (-110199530) (-110199523) by decide +kernel)
  have z7 := log_bounds (show logTest 877 5000 (-174068622) (-174068618) by decide +kernel)
  have z8 := log_bounds (show logTest 16610379 100000000 (-179514248) (-179514241) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f35,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line1 : intercept f35 plan f 1 ≤ offset 1 ∧ slopeAt f35 plan f 1 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 10936007 1280000 214520063 214520069 by decide +kernel)
  have z1 := log_bounds (show logTest 1007 1280000 (-714763976) (-714763972) by decide +kernel)
  have z2 := log_bounds (show logTest 1493 1280000 (-675382786) (-675382781) by decide +kernel)
  have z3 := log_bounds (show logTest 44281562897 20670675200000 (-614590296) (-614590287) by decide +kernel)
  have z4 := log_bounds (show logTest 610379 100000000 (-509884542) (-509884536) by decide +kernel)
  have z5 := log_bounds (show logTest 46089621 100000000 (-77458244) (-77458237) by decide +kernel)
  have z6 := log_bounds (show logTest 22739621 50000000 (-78791422) (-78791415) by decide +kernel)
  have z7 := log_bounds (show logTest 467 2000 (-145457322) (-145457318) by decide +kernel)
  have z8 := log_bounds (show logTest 22739621 100000000 (-148106140) (-148106133) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f35,W,f,plan,Fin.sum_univ_four] at *
  constructor <;> linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5,z6,z7,z8]

private theorem line2 : intercept f35 plan f 2 ≤ offset 2 ∧ slopeAt f35 plan f 2 ≤ commonSlope := by
  have z0 := log_bounds (show logTest 8751 1024 214545143 214545147 by decide +kernel)
  have z1 := log_bounds (show logTest 3 1024 (-583285953) (-583285950) by decide +kernel)
  have z2 := log_bounds (show logTest 1 1024 (-693147182) (-693147179) by decide +kernel)
  have z3 := log_bounds (show logTest 8859322199 4132730624000 (-614522342) (-614522333) by decide +kernel)
  have z4 := log_bounds (show logTest 443 1000 (-81418553) (-81418549) by decide +kernel)
  have z5 := log_bounds (show logTest 443 2000 (-150733271) (-150733267) by decide +kernel)
  have z2lo := Real.log_two_gt_d9.le
  have z2hi := Real.log_two_lt_d9.le
  norm_num [intercept,offset,commonSlope,slopeAt,cost,term,grad,J,Jp,V,Vp,
    base,q,r,ρ,LinePlan.α,A,LinePlan.μ,scaledPole,realPole,f35,W,f,plan,Fin.sum_univ_four] at *
  linarith only [z2lo,z2hi,z0,z1,z2,z3,z4,z5]

private theorem lines (i : Fin 3) : intercept f35 plan f i ≤ offset i ∧ slopeAt f35 plan f i ≤ commonSlope := by
  fin_cases i
  · exact line0
  · exact line1
  · exact line2

private theorem shape (i : Fin 3) :
    0 < r i ∧ 0 < ρ i ∧ plan.μ < plan.α i ∧
      r i ^ 2 * plan.μ * (2 * plan.α i - plan.μ) ≤ ρ i ^ 2 * 4 * (plan.α i - plan.μ) ^ 2 ∧
      plan.μ * f i ∈ Set.Icc 0 plan.μ := by
  fin_cases i <;> norm_num [r,ρ,LinePlan.α,LinePlan.μ,A,f,plan,Set.mem_Icc]

theorem valid : Valid f35 plan := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,decay,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_,?_,?_,support_of_tangents f35 plan f offset commonSlope shape lines ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [q,plan] at h
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,ρ,plan]
  · intro i
    fin_cases i <;> norm_num [ρ,plan]
  · intro i
    fin_cases i <;> norm_num [q,plan,scaledPole,realPole,f35]
  · intro i
    fin_cases i <;> norm_num [r,plan]
  · intro i
    fin_cases i <;> norm_num [s,plan]
  · intro i
    fin_cases i <;> norm_num [q,s,plan]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [q,s,plan]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r,q,scaledPole,realPole,f35,plan]
  · norm_num [Fin.sum_univ_four,plan,W]
  · norm_num [q,plan,scaledPole,realPole,f35]
  · norm_num [q,plan,scaledPole,realPole,f35]
  · norm_num [Fin.sum_univ_three,offset,commonSlope,LinePlan.μ,plan]

theorem arch : ArchBound f35 2619 2973 4408 154 60302 5747 (-1669964) := by
  have hA : Budget plan (-1669964) := by norm_num [Budget,LinePlan.μ,plan]
  exact @arch_of_valid f35 plan _ valid hA (by decide) (by decide) (by decide)

end Erdos699.Peaks.Eight.Hk.Neighbors.Real35First
