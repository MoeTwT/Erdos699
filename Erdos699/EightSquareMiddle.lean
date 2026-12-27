module

public import Erdos699.EightSquareMiddleWeights
public import Erdos699.EightSquareEndpoints
import all Erdos699.EightSquareBound
import all Erdos699.EightSquareHeight
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import Mathlib.Tactic

/-!
# The odd valuations in n-1 in the order 2071

After all square factors and the four small primes are removed, the
remaining cofactor of n-1 exceeds the hundredth root of n. It divides
the least common multiple of the two gcds in row one.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Erdos699.CyclicEight.Squares Slots Nine Residual

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

private theorem adjacent_coprime {a b m : ℕ} (hm : 0 < m) (ha : a ∣ m) (hb : b ∣ m-1) :
    b.Coprime a := by
  apply Nat.dvd_one.mp
  rw [← show m-(m-1) = 1 by omega]
  exact Nat.dvd_sub ((Nat.gcd_dvd_right b a).trans ha) ((Nat.gcd_dvd_left b a).trans hb)

private theorem middle_charge {n v R D : ℕ} (hn : 4 ≤ n) (hR : 0 < R) (hD : D ∣ 210)
    (hv : Squarefree v) (hd : v ∣ n-1) (hs : v ∣ 42^3 * (R*D*n*(n-2))) :
    log v ≤ log R + 332 := by
  have hc := adjacent_coprime (by omega : 0 < n) (dvd_refl n) hd
  have hc' := (adjacent_coprime (by omega : 0 < n-1) hd
    (by rw [show n-1-1 = n-2 by omega] : n-2 ∣ n-1-1)).symm
  rw [← mul_assoc, ← mul_assoc] at hs
  have hv' := hc.dvd_of_dvd_mul_right (hc'.dvd_of_dvd_mul_right hs)
  have hdp := Nat.pos_of_dvd_of_pos hD (by decide : 0 < 210)
  have hle : (v:ℝ) ≤ 42^3 * ((R:ℝ)*210) := by
    exact_mod_cast (Nat.le_of_dvd (by positivity : 0 < 42^3 * (R*D)) hv').trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide : 0 < 210) hD)))
  have h := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hv.ne_zero) hle
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow] at h
  have h42 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)
  have h210 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 210)
  push_cast at h
  linarith only [h,h42,h210]

private theorem middle_log {n : ℕ} (hn : 4 ≤ n)
    (ht : 125760000 ≤ 40*low 9 1000000 n 2 + 100*low 9 1000000 n 3 + 25*low 9 1000000 n 7) :
    (12576/100:ℝ) * log n ≤ 40 * (depth n 9 2 * log 2) + 100 * (depth n 9 3 * log 3) +
        25 * (depth n 9 7 * log 7) := by
  have hn0 : 0 < n := by omega
  have h₁ := level_log hn0 Nat.prime_two.pos
  have h₂ := level_log hn0 Nat.prime_three.pos
  have h₃ := level_log hn0 (by decide : 0 < 7)
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast show 1 ≤ n by omega)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht) hlog
  push_cast at h h₁ h₂ h₃
  linarith only [h,h₁,h₂,h₃]

theorem middle_square_quotient {n j T R D : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,7,1⟩)
    (he : n-1 = T^2 * (R*D)) (hD : D ∣ 210) : n < R^100 := by
  obtain ⟨ha,hb,hd⟩ := SquareWeights.peaks hij hj hbad (.inr hr)
  have hn : 4 ≤ n := by omega
  have eq : n*(n-1)*(n-2) = T^2 * (R*D*n*(n-2)) := by rw [he]; ring
  obtain ⟨U,V,W,u,v,w,eu,ev,ew,hu,hv,hw,hs⟩ :=
    support (by omega) ha.2 hb.2 hd.2 eq
  have hR : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  have hch := middle_charge hn hR hD hv (dvd_of_mul_left_eq _ ev)
    ((dvd_mul_of_dvd_left (dvd_mul_left v u) w).trans hs)
  have hlarge := large hij hj hbad
  have h₁ := (signs (U:=1) (V:=V) (W:=1) (global_of_spectral @Spectral.inequality localBridge)
    hlarge (by clear hlarge; omega) ha.1 hb.1 hd.1
    (by simpa only [one_pow, mul_one,top] using hb.2)
    ⟨v,ev.symm⟩ (by simpa only [one_pow, mul_one,top] using ha.2)).1
  have hl := log_lower le_rfl hlarge
  clear hlarge
  have he₁ := decomp (by omega) (by decide) ev
  have ht₁ := lower_shift hn (by decide : 1 ≤ 2)
  have hbnd := middle_log hn (MiddlePeaks.middle_weight hij hj hbad hr)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one,add_zero] at he₁ h₁
  have hn0 : 0 < n := by omega
  suffices (n:ℝ) < (R:ℝ)^100 by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  push_cast
  linarith only [hbnd,hch,he₁,ht₁,h₁,hl]

theorem squarefree_middle {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,7,1⟩) :
    ∃ T R D : ℕ, n-1 = T^2 * (R*D) ∧ D ∣ 210 ∧ Squarefree (R*D) ∧ R.Coprime 210 ∧
      n < R^100 ∧ R ∣ j*(n-j) ∧ R ∣ common n j 1 := by
  obtain ⟨T,Q,hQ,hs⟩ := exists_sq_mul_squarefree (n-1)
  let D := Q.gcd 210
  let R := Q/D
  have hD : D ∣ 210 := Nat.gcd_dvd_right _ _
  have hRD : R*D = Q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr' : n-1 = T^2*(R*D) := by rw [hRD,hQ]
  have hcop : R.Coprime 210 := Nat.coprime_div_gcd_of_squarefree hs
  have hDR : R ∣ Q := dvd_of_mul_right_eq _ hRD
  have hd := hDR.trans (dvd_of_mul_left_eq _ hQ)
  obtain ⟨hj',hc⟩ := endpoint_squarefree_dvd hij hj hbad (hs.squarefree_of_dvd hDR) hcop
    (dvd_mul_of_dvd_right hd n)
  have hp := adjacent_coprime (by omega : 0 < n) (common_dvd n j 0) hd
  exact ⟨T,R,D,hr',hD,hRD.symm ▸ hs,hcop,middle_square_quotient hij hj hbad hr hr' hD,
    hj',hp.dvd_of_dvd_mul_left hc⟩

end Erdos699.Peaks.Eight
