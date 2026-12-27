module

public import Erdos699.EightFourFloorGain

/-!
# Lower bound for the equal-multiplicity four-pole determinant

The factorial inequality is used with 250R rows and total degree 10000R.
The two extra columns and higher prime powers together cost at most
309 millionths of kS.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.EqualFloor
open Erdos699.Seven.Analytic Finset Real Floor

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

private theorem lcm (n : ℕ) :
    log (Nat.lcmUpto n : ℝ) ≤ 1082/1000 * (n:ℝ) := by
  refine (Cheb39.lcm_sharp n).trans ?_
  have he : (Cheb39.rate:ℝ) = 39/25 := by norm_num [Cheb39.rate]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

private theorem fees {S k : ℕ} (hs : 50000000 ≤ S) (hk : 1250000 ≤ k) :
    2 * log (Nat.lcmUpto S : ℝ) + 2 * (k:ℝ) * log (Nat.lcmUpto S.sqrt : ℝ) ≤
      309/1000000 * k * (S:ℝ) := by
  have hu : 7071 ≤ S.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hx : 7071 * S.sqrt ≤ S :=
    (Nat.mul_le_mul_right _ hu).trans (Nat.sqrt_le _)
  have hy : (7071:ℝ) * S.sqrt ≤ S := by exact_mod_cast hx
  have hk' : (1250000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := Nat.cast_nonneg (α:=ℝ) k
  have hs0 := Nat.cast_nonneg (α:=ℝ) S
  linarith only [lcm S, mul_le_mul_of_nonneg_left (lcm S.sqrt) hk0,
    mul_le_mul_of_nonneg_left hy hk0, mul_le_mul_of_nonneg_right hk' hs0, hs0]

/-- The floor certificate with base 80 for four equal multiplicities. -/
theorem explicit_bound {m : Fin 4 → ℕ} {r A : ℕ}
    {P B : List Rated} {C : List Tail}
    (hb : Sharp.budget P B C 800000 100000000000 (2^1270) 5000 34 (39/50))
    (hr : 5000 ≤ r)
    (hc : Test P B C m (10000*r) (250*r) (800000*r) 100000000000)
    (ha : 0 < A)
    (hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best m p (250*r))) ≤ A * (∏ p ∈ s, p)^2) :
    87720/1000000 * ((250*r:ℕ):ℝ) * ((10000*r:ℕ):ℝ) ≤ log (A:ℝ) := by
  have hg := numerator_bound Sharp.sharp39 hb hr hc (by omega) (by omega) (by omega) ha hprod
  have hf := fees (S:=10000*r) (k:=250*r) (by omega) (by omega)
  have hlog : 0 ≤ log ((800000*r:ℕ):ℝ) := log_nonneg (by
    exact_mod_cast (show 1 ≤ 800000*r by omega))
  have h₂ := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ ((250*r:ℕ):ℝ) * r by positivity)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (250*r)) hlog
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hg
  have h₁ := Nat.cast_nonneg (α:=ℝ) (250*r)
  have h₀ : (0:ℝ) ≤ ((250*r:ℕ):ℝ) * r := by positivity
  push_cast at hg hf h₂ hn h₁ h₀ ⊢
  linarith only [hg,hf,h₂,hn,h₁,h₀]

end Erdos699.Peaks.Eight.FourPoint.EqualFloor
