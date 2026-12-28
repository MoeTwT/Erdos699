module

public import Erdos699.QuarticRows

/-!
# The three full-row statements in Martini's UniformGap

These statements match the public theorems in N. F. Martini,
rolottr/erdos-699-binomial-gcd, tag v0.6.1, Solution.lean.
The index-three proof uses only the odd factor and the size bound,
so the divisibility condition on C is redundant here.
-/

@[expose] public section
namespace Erdos699.MartiniRows

theorem i4_half_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 2 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  quartic_prime_power_rows hp hp5 he (Or.inl rfl) ht hn hj h2

theorem even_multiple_prime_power_row (n j C p e : ℕ) (_hC : 4 ∣ C) (hp : p.Prime) (hp5 : 5 ≤ p)
    (_he : 0 < e) (hx : 4 * C ≤ p ^ e) (hn : n = C * p ^ e) (hj : 4 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  have hu : Odd (p^e) := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))).pow
  have hpow : p^e ≤ (p^e)^3 := Nat.le_self_pow (by decide) _
  exact cubic_odd_factor_row hu hn (by omega) hj h2

theorem i4_three_prime_power_row (n j p e t : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e)
    (ht : t < 4) (hn : n = 3 * p ^ e + t) (hj : 5 ≤ j) (h2 : j ≤ n / 2) :
    ∃ q : ℕ, q.Prime ∧ 4 ≤ q ∧ q ∣ Nat.gcd (n.choose 4) (n.choose j) :=
  quartic_prime_power_rows hp hp5 he (Or.inr rfl) ht hn hj h2

end Erdos699.MartiniRows
