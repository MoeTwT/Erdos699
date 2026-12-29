module

public import Erdos699.ShiftedSlope

/-!
# Whole-row tests stated in terms of a prime power dividing a shifted row

The comparison uses the strict gap between the two offsets. Equality in
the lower bound on the prime power is therefore allowed in both tests.
-/

@[expose] public section
namespace Erdos699.Row.Shift

private theorem remove_cofactor {P c B t m k d : ℕ} (hP : 0 < P)
    (hd : m = P * c) (hm : m < k) (h : B * t^(d+1) * m^d ≤ P^(d+1)) :
    B * (c*t)^(d+1) < k := by
  apply Nat.lt_of_mul_lt_mul_right (a := P^(d+1))
  calc
    B * (c*t)^(d+1) * P^(d+1) = B * t^(d+1) * m^d * m := by
      rw [hd, mul_pow, mul_pow, pow_succ c, pow_succ P]
      ring
    _ ≤ P^(d+1) * m := Nat.mul_le_mul_right _ h
    _ < P^(d+1) * k := Nat.mul_lt_mul_of_pos_left hm (pow_pos hP _)
    _ = k * P^(d+1) := Nat.mul_comm _ _

/-- A large prime power at offset three or four covers the entire column
in this row. No condition on the small prime divisors of the row is needed. -/
theorem prime_divisor_cube {n i j t p e : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (ht : t < i) (ht3 : 3 ≤ t) (hp : p.Prime) (hip : i ≤ p) (hP : i < p^e)
    (hd : p^e ∣ n-t) (h : extra i * t^3 * (n-t)^2 ≤ (p^e)^3) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨c,hc⟩ := hd
  have hn : n = c * p^e + t := by rw [Nat.mul_comm c]; omega
  apply prime_power_row hi hij hj ht (.inr ht3) hp hip hP hn
  rw [max_eq_left (by omega : 2 ≤ t)]
  exact remove_cofactor (d:=2) (pow_pos hp.pos e) hc (by omega) h

/-- The quadratic test also allows offset two when the first offset
is prime to six. -/
theorem prime_divisor_square {n i j t p e : ℕ}
    (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n / 2)
    (ht : t < i) (ht2 : 2 ≤ t) (h2 : ¬2 ∣ n-1) (h3 : ¬3 ∣ n-1)
    (hp : p.Prime) (hip : i ≤ p) (hP : i < p^e)
    (hd : p^e ∣ n-t) (h : extra i * t^2 * (n-t) ≤ (p^e)^2) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨c,hc⟩ := hd
  have hn : n = c * p^e + t := by rw [Nat.mul_comm c]; omega
  apply prime_power_row_square hi hij hj ht (by omega) h2 h3 hp hip hP hn
  rw [max_eq_left (by omega : 1 ≤ t)]
  exact remove_cofactor (d:=1) (pow_pos hp.pos e) hc (by omega) (by simpa only [pow_one] using h)

end Erdos699.Row.Shift
