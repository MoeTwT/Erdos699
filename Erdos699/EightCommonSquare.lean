module

public import Erdos699.EightCommonThreeWeights
public import Erdos699.EightSquareKernel
import all Erdos699.EightSquareBound
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import Mathlib.Tactic

/-!
# Square divisors of three consecutive terms in two orders

The interpolation and capped product estimates give different lower
bounds in the two orders. Charging each residual prime at the largest
of the three coefficients then gives exponents 19/100 and 23/100.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Erdos699.CyclicEight.Squares Slots Nine

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private theorem three_weight_log {n r : ℕ} (hn : 4 ≤ n)
    (ht : 55010000 + 750000*r ≤
      20*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7) :
    (5501/100 + 3/4*(r:ℝ))*log n ≤
      20*(depth n 9 2 * log 2) + 50*(depth n 9 3 * log 3) + 25*(depth n 9 7 * log 7) := by
  have hn0 : 0 < n := by omega
  have h₁ := level_log hn0 Nat.prime_two.pos
  have h₂ := level_log hn0 Nat.prime_three.pos
  have h₃ := level_log hn0 (by decide : 0 < 7)
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast show 1 ≤ n by omega)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht) hlog
  push_cast at h h₁ h₂ h₃
  linarith only [h,h₁,h₂,h₃]

private theorem square_bound {n j T R r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩)
    (ht : 55010000 + 750000*r ≤
      20*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7)
    (he : n*(n-1)*(n-2) = T^2 * R) : n^r < R^100 := by
  obtain ⟨ha,hb,hd⟩ := SquareWeights.peaks hij hj hbad hr
  have hn : 4 ≤ n := by omega
  have hlarge := large hij hj hbad
  obtain ⟨U,V,W,u,v,w,eu,ev,ew,hu,hv,hw,hs⟩ :=
    support (by clear hlarge; omega) ha.2 hb.2 hd.2 he
  have hl := log_lower le_rfl hlarge
  have hlocal := (residual (global_of_spectral @Spectral.inequality localBridge)
    hlarge hn ha.1 hb.1 hd.1 eu ev ew).1
  clear hlarge
  have hR : 0 < R := Nat.pos_of_mul_pos_left (show 0 < T^2 * R by
    rw [← he]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hnu := Nat.pos_of_ne_zero hu.ne_zero
  have hnv := Nat.pos_of_ne_zero hv.ne_zero
  have hnw := Nat.pos_of_ne_zero hw.ne_zero
  have hs' : (u:ℝ)*v*w ≤ (42:ℝ)^3 * R := by
    exact_mod_cast Nat.le_of_dvd (by positivity : 0 < 42^3 * R) hs
  have hh := log_le_log (by positivity) hs'
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow] at hh
  have h42 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)
  have h₀ : 0 ≤ log u := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu.ne_zero)
  have h₃ : 0 ≤ log w := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw.ne_zero)
  have hlower := three_weight_log hn ht
  have hn0 : 0 < n := by omega
  suffices (n:ℝ)^r < (R:ℝ)^100 by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  push_cast at hh ⊢
  linarith only [hh,hlocal,hlower,hl,h42,h₀,h₃]

theorem square2061 {n j T R : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩)
    (he : n*(n-1)*(n-2) = T^2 * R) : n^19 < R^100 := by
  obtain ⟨hn,hl⟩ := (lower_cases hij hj hbad).1 hr
  exact square_bound hij hj hbad (.inl hr) (three6 hn hl) he

theorem square2071 {n j T R : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,7,1⟩)
    (he : n*(n-1)*(n-2) = T^2 * R) : n^23 < R^100 := by
  obtain ⟨hn,hl⟩ := (lower_cases hij hj hbad).2 hr
  exact square_bound hij hj hbad (.inr hr) (three7 hn hl) he

theorem of_small_quotient {n j T R : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : (residues n 3 = ⟨2,0,6,1⟩ ∧ R^100 ≤ n^19) ∨
      (residues n 3 = ⟨2,0,7,1⟩ ∧ R^100 ≤ n^23))
    (he : n*(n-1)*(n-2) = T^2 * R) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  rcases hr with ⟨hr,hR⟩|⟨hr,hR⟩
  · exact (square2061 hij hj hbad hr he).not_ge hR
  · exact (square2071 hij hj hbad hr he).not_ge hR

end Erdos699.Peaks.Eight.CommonPeaks
