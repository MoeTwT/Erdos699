module

public import Mathlib

@[expose] public section

namespace Erdos699.Peaks.Eight

/-- For an 8-smooth row with only one prime occurring to exponent at least three,
the gcd with 210³ captures all the other prime powers. -/
theorem row_smooth_form {n p : ℕ} (hn : 0 < n)
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 8) (hd : p^3 ∣ n)
    (ho : ∀ q : ℕ, q.Prime → q < 8 → q ≠ p → ¬ q^3 ∣ n) :
    ∃ e : ℕ, n = Nat.gcd n 9261000 / p^3 * p^(3+e) := by
  have hsmall : ∀ q : ℕ, q.Prime → q < 8 → q^3 ∣ 9261000 := by
    intro q hq hlt
    revert hq
    interval_cases q <;> decide
  have hprime : p.Prime := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hpg := Nat.dvd_gcd hd (hsmall p hprime (by omega))
  have hg := (Nat.gcd_pos_of_pos_left 9261000 hn).ne'
  have hM : (9261000 : ℕ) ≠ 0 := by decide
  refine ⟨n.factorization p - (Nat.gcd n 9261000).factorization p, ?_⟩
  rw [pow_add, ← mul_assoc, Nat.div_mul_cancel hpg]
  apply Nat.eq_of_factorization_eq hn.ne' (mul_ne_zero hg (pow_ne_zero _ hprime.ne_zero))
  intro q
  rw [Nat.factorization_mul hg (pow_ne_zero _ hprime.ne_zero), add_apply]
  by_cases heq : q = p
  · subst q
    rw [Nat.factorization_pow_self hprime]
    exact (Nat.add_sub_of_le
      ((Nat.factorization_le_iff_dvd hg hn.ne').mpr (Nat.gcd_dvd_left _ _) p)).symm
  rw [hprime.factorization_pow, Finsupp.single_eq_of_ne heq, add_zero,
    Nat.factorization_gcd hn.ne' hM, Finsupp.inf_apply]
  symm
  apply inf_eq_left.mpr
  by_cases hq : q.Prime
  · by_cases hqn : q ∣ n
    · have hlt := hs q hq hqn
      have hlow := (hq.pow_dvd_iff_le_factorization hM).mp (hsmall q hq hlt)
      have hhigh := mt (hq.pow_dvd_iff_le_factorization hn.ne').mpr (ho q hq hlt heq)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n hq]
    exact Nat.zero_le _

end Erdos699.Peaks.Eight
