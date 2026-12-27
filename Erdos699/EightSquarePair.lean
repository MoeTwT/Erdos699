module

public import Erdos699.EightSquareBound
import all Erdos699.EightSquareBound
import all Erdos699.EightSquareHeight
import Mathlib.Tactic

/-!
# A large squarefree factor from the first two terms alone

Any square may be removed from the product. The extra factor D accounts
for the possible removal of the four small primes from a squarefree part.
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight.Squares
open Real OAI.NumberTheory.Beal.Cyclic Erdos699.Peaks.Slots Erdos699.Peaks.Nine
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

private theorem pair_support {n u v w D R : ℕ} (hn : 2 < n) (hu : u ∣ n) (hv : v ∣ n-1)
    (hs : u*v*w ∣ 42^3 * (R*D*(n-2))) : u*v ∣ 2*42^3 * D * R := by
  let c := 42^3 * (R*D)
  have h₀ : u*v ∣ c*(n-2) := by
    simpa only [c,mul_assoc] using (dvd_mul_right (u*v) w).trans hs
  have h₁ : u*v ∣ c*(n*(n-1)) := dvd_mul_of_dvd_right (Nat.mul_dvd_mul hu hv) c
  have h₂ : n*(n-1) = (n-2)*(n+1)+2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [hk,show 2+k-1 = k+1 by omega,show 2+k-2 = k by omega]
    ring
  have h₃ : u*v ∣ c*2 := by
    rw [h₂, mul_add, ← mul_assoc] at h₁
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h₀ (n+1))).mpr h₁
  rwa [show 2*42^3 * D * R = c*2 by unfold c; ring]

private theorem lower_pair {n : ℕ} (hn : 4 ≤ n)
    (ht : 82510000 ≤ 40*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7) :
    (8251/100:ℝ) * log n ≤ 40 * (depth n 9 2 * log 2) + 50 * (depth n 9 3 * log 3) +
        25 * (depth n 9 7 * log 7) := by
  have hn0 : 0 < n := by omega
  have h₁ := level_log hn0 Nat.prime_two.pos
  have h₂ := level_log hn0 Nat.prime_three.pos
  have h₃ := level_log hn0 (by decide : 0 < 7)
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast show 1 ≤ n by omega)
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht) hlog
  push_cast at h h₁ h₂ h₃
  linarith only [h,h₁,h₂,h₃]

private theorem charge {u v R D : ℕ} (hR : 0 < R) (hD : D ∣ 210)
    (hu : Squarefree u) (hv : Squarefree v) (hs : u*v ∣ 2*42^3 * D * R) :
    50*log u + 75*log v ≤ 75*log R + 26000 := by
  have hu₀ := Nat.pos_of_ne_zero hu.ne_zero
  have hv₀ := Nat.pos_of_ne_zero hv.ne_zero
  have hdu := Nat.le_of_dvd (by decide : 0 < 210) hD
  have hd₀ := Nat.pos_of_dvd_of_pos hD (by decide : 0 < 210)
  have le : (u:ℝ)*v ≤ 2*42^3*210*(R:ℝ) := by
    exact_mod_cast (Nat.le_of_dvd (by positivity : 0 < 2*42^3 * D * R) hs).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdu))
  have hh := log_le_log (by positivity) le
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),log_pow] at hh
  have h42 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)
  have h210 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 210)
  have h₀ : 0 ≤ log u := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu.ne_zero)
  push_cast at hh
  linarith only [hh,h42,h210,h₀,Real.log_two_lt_d9]

theorem pair_bound (global : Global Shape.Local) {n T R D : ℕ}
    (hlarge : 2^100000000 ≤ n) (hn : 4 ≤ n)
    (ha : 3 ≤ depth n 9 2 ∧ top n 9 2 ∣ n-2)
    (hb : 3 ≤ depth n 9 3 ∧ top n 9 3 ∣ n)
    (hd : 3 ≤ depth n 9 7 ∧ top n 9 7 ∣ n-1)
    (ht : 82510000 ≤ 40*low 9 1000000 n 2 + 50*low 9 1000000 n 3 + 25*low 9 1000000 n 7)
    (he : n*(n-1) = T^2 * (R*D)) (hD : D ∣ 210) : n < R^10 := by
  have hn' : 2 < n := by clear hlarge; omega
  have eq : n*(n-1)*(n-2) = T^2 * (R*D*(n-2)) := by rw [he,mul_assoc (T^2)]
  obtain ⟨U,V,W,u,v,w,eu,ev,ew,hu,hv,hw,hs⟩ :=
    support hn' ha.2 hb.2 hd.2 eq
  have h₁ := (signs (U:=U) (V:=V) (W:=1) global hlarge hn' ha.1 hb.1 hd.1
    ⟨u,eu.symm⟩ ⟨v,ev.symm⟩ (by simpa only [one_pow, mul_one,top] using ha.2)).1
  have hl := log_lower le_rfl hlarge
  clear hlarge
  have hR : 0 < R := Nat.pos_of_ne_zero (by
    rintro rfl
    have hpos : n*(n-1) ≠ 0 := mul_ne_zero (by omega) (by omega)
    simp at he
    omega)
  have hs' := pair_support hn' (dvd_of_mul_left_eq _ eu) (dvd_of_mul_left_eq _ ev) hs
  have hch := charge hR hD hu hv hs'
  have he₀ := decomp (by omega) (by decide) eu
  have he₁ := decomp (by omega) (by decide) ev
  have ht₁ := lower_shift hn (by decide : 1 ≤ 2)
  have hbnd := lower_pair hn ht
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Real.log_one,add_zero] at he₀ he₁ h₁
  have hn0 : 0 < n := by omega
  suffices (n:ℝ) < (R:ℝ)^10 by exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow]
  push_cast
  linarith only [hbnd,hch,he₀,he₁,ht₁,h₁,hl]

end Erdos699.CyclicEight.Squares
