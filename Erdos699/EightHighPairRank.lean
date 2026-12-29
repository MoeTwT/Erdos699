module

public import Erdos699.EightNext25RankFloor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reusing a floor estimate above its original threshold

The entropy certificate remains at R ≥ t. The column and prime-power
corrections use R ≥ r, so their contribution falls when r is increased.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Erdos699.Seven.Analytic FourPoint FourPoint.Floor Real

set_option maxHeartbeats 2500000
set_option Elab.async false

private theorem high_lcm (n : ℕ) :
    log (Nat.lcmUpto n : ℝ) ≤ 1082/1000 * (n:ℝ) := by
  refine (Cheb39.lcm_sharp n).trans ?_
  have he : (Cheb39.rate:ℝ) = 39/25 := by norm_num [Cheb39.rate]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

private theorem high_rank_fees {S K u v F : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hk : u ≤ K) (hs : v ≤ S.sqrt)
    (hf : 2164000 * (u + v) ≤ F * (u * v)) :
    2 * log (Nat.lcmUpto S : ℝ) + 2 * (K:ℝ) * log (Nat.lcmUpto S.sqrt : ℝ) ≤
      (F:ℝ)/1000000 * K * (S:ℝ) := by
  have h₁ : u*v*S ≤ v*K*S := by
    rw [Nat.mul_comm u v]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  have h₂ : u*v*K*S.sqrt ≤ u*K*S := by
    rw [Nat.mul_right_comm u v K, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hs).trans (Nat.sqrt_le _))
  have h₃ : 2164000 * (u*v) * (S+K*S.sqrt) ≤ F * (u*v) * K * S := by
    calc
      _ = 2164000 * (u*v*S + u*v*K*S.sqrt) := by rw [Nat.mul_assoc, Nat.mul_add (u*v),
            ← Nat.mul_assoc (u*v) K]
      _ ≤ 2164000 * (v*K*S + u*K*S) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
      _ = 2164000 * (u+v) * K * S := by
        rw [Nat.add_comm (v*K*S), ← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
  have h₄ : 2164000 * ((u:ℝ)*v) * (S+(K:ℝ)*S.sqrt) ≤ F * ((u:ℝ)*v) * K * S := by
    exact_mod_cast h₃
  have h₅ : 2164000 * ((S:ℝ)+(K:ℝ)*S.sqrt) ≤ (F:ℝ) * K * S := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < u*v)).mp
    linarith only [h₄]
  linarith only [high_lcm S, mul_le_mul_of_nonneg_left (high_lcm S.sqrt)
    (Nat.cast_nonneg (α:=ℝ) K), h₅]

theorem pairRank_of_later_floor {x y z w k r B F E U d h t : ℕ}
    {P N : List Rated} {C : List Tail}
    (hb : Sharp.budget P N C U d (2^E) t h (39/50)) (htr : t ≤ r)
    (ht : ∀ R : ℕ, Test P N C (fun i => ![x,y,z,w] i * R)
      (10000*R) (k*R) (U*R) d)
    (hU : 10000 ≤ U) (hk : 9 ≤ k*r)
    (hf : 2164000 * (k*r + (10000*r).sqrt) ≤ F * (k*r * (10000*r).sqrt))
    (hB : (B+F)*100000000 ≤ E*6931471803) :
    PairRank x y z w k r B := by
  intro R A hR ha hprod
  have hr := hb.2.2.2.1
  have hR₀ := hr.trans_le (htr.trans hR)
  have hS : 0 < 10000*R := by positivity
  have hN : 10000*R ≤ U*R := Nat.mul_le_mul_right _ hU
  have hK : k*r ≤ k*R := Nat.mul_le_mul_left _ hR
  have hm : ![x*R,y*R,z*R,w*R] = (fun i => ![x,y,z,w] i * R) := by
    funext i
    fin_cases i <;> rfl
  rw [hm] at hprod
  have hg := numerator_bound Sharp.sharp39 hb (htr.trans hR) (ht R) hS hN (hk.trans hK) ha hprod
  have hv : 1 ≤ (10000*r).sqrt := Nat.le_sqrt'.mpr (by omega)
  have hs : (10000*r).sqrt ≤ (10000*R).sqrt :=
    Nat.le_sqrt.mpr ((Nat.sqrt_le _).trans (Nat.mul_le_mul_left _ hR))
  have hcost := high_rank_fees (show 0 < k*r by omega) hv hK hs hf
  have hlog : 0 ≤ log ((U*R:ℕ):ℝ) := log_nonneg (by exact_mod_cast hS.trans_le hN)
  have hconv : ((B:ℝ)+F) * 100000000 ≤ (E:ℝ) * 6931471803 := by exact_mod_cast hB
  have he : ((B:ℝ)+F) * 10000 / 1000000 ≤ (E:ℝ) * log 2 := by
    linarith only [hconv, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) E)]
  have he' := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ ((k*R:ℕ):ℝ) * R by positivity)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k*R)) hlog
  have h₁ := Nat.cast_nonneg (α:=ℝ) (k*R)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hg
  push_cast at hg hcost he' hn h₁ ⊢
  linarith only [hg,hcost,he',hn,h₁]

end Erdos699.Peaks.Eight.Hk
