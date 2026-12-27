module

public import Erdos699.EightFourLocalCost
public import Erdos699.EightFourLocalPoles
public import Erdos699.EightJointSlots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Denominator bound directly from the exceptional peak positions

The scale and the four orders are the only numerical inputs. At the three
bad primes, the prescribed divisible terms give the required valuations
and the lower levels give their logarithmic costs.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Real Six2061 Slots Nine
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

theorem depth_budget {n R p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hr : 12185*(R:ℝ) ≤ log n) :
    budget R (low 9 1000000 n p) ≤ (depth n 9 p:ℝ) * log p := by
  have he : (n:ℝ)^(low 9 1000000 n p) ≤ ((p:ℝ)^(depth n 9 p))^1000000 := by
    exact_mod_cast low_pow 9 1000000 n hp
  have hs := log_le_log (by positivity) he
  rw [log_pow, log_pow, log_pow, Nat.cast_ofNat] at hs
  have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (low 9 1000000 n p))
  unfold budget
  linarith only [hs,hh]

theorem top_bound {n p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hd : top n 9 p ∣ x) :
    Bound p (depth n 9 p) (x:ℚ) := by
  right
  rw [padicValRat.of_nat, Nat.multiplicity_eq_factorization hp]
  exact Int.ofNat_le.mpr ((hp.pow_dvd_iff_le_factorization hx).mp hd)

theorem denominator_input {R n t : ℕ} {m : Fin 4 → ℕ} {P : ℚ[X]}
    {col : Fin (432*R) ↪ Fin (432*R+2)}
    (hin : JointSlots.Input n ⟨2,0,t,1⟩) (hlog : 12185*(R:ℝ) ≤ log n)
    (hR : 0 < R) (h₀ : m 0 = 2516*R) (h₁ : m 1 = 2392*R)
    (h₂ : m 2 = 2639*R) (h₃ : m 3 = 2453*R)
    (hp : ∀ i, (X-C (poles i))^(m i) ∣ P-C (values n i))
    (hn : ((hankel (denominator poles m) P (432*R)).submatrix id col).det ≠ 0) :
    let q := ((hankel (denominator poles m) P (432*R)).submatrix id col).det
    ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ Set.Icc (0:ℝ) 1,
      log (q.den:ℝ) ≤ volume R *
        (lossTwo (levels n).a x + lossThree (levels n).b y + lossSeven (levels n).d z) := by
  have hn14 := hin.hn14
  have hn0 : 0 < n := by omega
  have hm : ∀ i, 0 < m i := by
    intro i
    fin_cases i
    · change 0 < m 0
      rw [h₀]
      positivity
    · change 0 < m 1
      rw [h₁]
      positivity
    · change 0 < m 2
      rw [h₂]
      positivity
    · change 0 < m 3
      rw [h₃]
      positivity
  have hv₂ : Bound 2 (depth n 9 2) (values n 2) := by
    have hd := top_bound (n:=n) (x:=n-2) (p:=2) (by decide) (by omega) hin.h2
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] at hd
    exact hd
  have hv₃ : Bound 3 (depth n 9 3) (values n 3) := by
    exact top_bound (n:=n) (x:=n) (p:=3) (by decide) hn0.ne' (by simpa using hin.h3)
  have hv₇ : Bound 7 (depth n 9 7) (values n 1) := by
    have hd := top_bound (n:=n) (x:=n-1) (p:=7) (by decide) (by omega) hin.h7
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hd
    exact hd
  refine denominator_loss (a:=(levels n).a) (b:=(levels n).b) (d:=(levels n).d)
    (A:=depth n 9 2) (B:=depth n 9 3) (E:=depth n 9 7) hR h₀ h₁ h₂ h₃ hp ?_ ?_ ?_
    (two_bound hm hp hv₂) (three_bound hm hp hv₃) (seven_bound hm hp hv₇) hn
  · simpa only [levels,Quad.pack,Nat.cast_ofNat] using depth_budget (p:=2) hn0 (by decide) hlog
  · simpa only [levels,Quad.pack,Nat.cast_ofNat] using depth_budget (p:=3) hn0 (by decide) hlog
  · simpa only [levels,Quad.pack,Nat.cast_ofNat] using depth_budget (p:=7) hn0 (by decide) hlog

end Erdos699.Peaks.Eight.FourPoint.Local
