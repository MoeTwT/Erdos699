module

public import Erdos699.EightNeighborRank
public import Erdos699.EightNext25Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Local denominator bounds at the two complementary primes

Besides the large prime powers used for the peak terms, the neighboring
integer poles have small factors. Each factor contributes at most its
logarithm times the excess of the combined multiplicity over the row count.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Polynomial Real Slots Nine FourPoint FourPoint.Local
set_option maxHeartbeats 2600000
set_option Elab.async false

theorem cost_extra {k R p I e U : ℕ} {q : ℚ} (hp : p.Prime) (hk : 2*k ≤ I)
    (hhi : 1000000000 * (e * log p) ≤ (U:ℝ))
    (hv : ∃ u : ℕ, u ≤ k*R ∧
        (u:ℤ)*(0:ℕ) + (e:ℤ)*u*((u:ℤ)-(I*R:ℕ)) ≤ padicValRat p q) :
    1000000000 * ((q.den.factorization p:ℝ)*log p) ≤
      (k:ℝ)*R*R * (((I-k)*U:ℕ):ℝ) := by
  obtain ⟨u,hu,hv⟩ := hv
  have hd : q.den.factorization p ≤ e*(k*R)*((I-k)*R) := by
    rcases q.num_or_den_zero_padicVal hp with hq|hq
    · simp only [padicValRat_def, hq, Nat.multiplicity_eq_factorization hp, Nat.cast_zero,
        zero_sub, mul_zero, zero_add] at hv
      have hm : (k*R:ℕ) + u ≤ I*R := by
        have h := Nat.mul_le_mul_right R hk
        rw [mul_assoc] at h
        omega
      have hu' : (u:ℤ) ≤ (k*R:ℕ) := by exact_mod_cast hu
      have hm' : ((k*R:ℕ):ℤ) + u ≤ (I*R:ℕ) := by exact_mod_cast hm
      have hx := mul_nonneg (Int.natCast_nonneg e)
        (mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hm'))
      apply Int.ofNat_le.mp
      push_cast [Nat.cast_sub (by omega : k ≤ I)] at hv hx ⊢
      linarith only [hx,hv]
    · rw [Nat.multiplicity_eq_factorization hp] at hq
      rw [hq]
      exact Nat.zero_le _
  have hl : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.2 hd) (log_nonneg hl)
  have h₂ := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (k:ℝ)*R*R*(↑(I-k:ℕ):ℝ) by positivity)
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem valuation {p a e b : ℕ} (hp : Nat.Prime p) (hb : ¬p ∣ b)
    (he : a = p^e*b) : padicValRat p a = (e:ℤ) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by rintro rfl; exact hb (dvd_zero _))
  have hpb : padicValRat p b = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hb, Nat.cast_zero]
  rw [he,Nat.cast_mul,Nat.cast_pow,padicValRat.mul (pow_ne_zero _ hp') hb',
    padicValRat.pow, padicValRat.self hp.one_lt, hpb, mul_one, add_zero]

theorem integral (p a : ℕ) : Bound p 0 a := by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

end Erdos699.Peaks.Eight.Hk.Neighbors
