module

public import Erdos699.EightAPCost
public import Erdos699.EightAPWeighted

/-!
# Scaling the two coefficient bounds

The first bound absorbs the row number through H. The second one
absorbs the distance from the middle position to an endpoint.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP

def approximants (u : CostRow) (P Q : ℚ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ c d : ℤ, d ≠ 0 →
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^20 * P^r ∧ |(q:ℚ)| ≤ 2^20 * Q^r

theorem ready_of_approximants {u : CostRow} {P Q : ℚ} (hJ : 0 < u.J)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : u.H*P ≤ u.J) (hq : Q ≤ u.J)
    (ha : approximants u P Q) : u.ready := by
  intro r n hr hn c d hc hd hd0
  obtain ⟨p,q,h,h2,h3,h7,hp',hq'⟩ := ha r hr c d hd0
  refine ⟨p,q,h,h2,h3,h7,?_⟩
  have hcp : (c.natAbs:ℚ) * p.natAbs ≤ 2^20 * (u.J:ℚ)^r := by
    rw [show (p.natAbs:ℚ)=|(p:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine (mul_le_mul (show (c.natAbs:ℚ) ≤ (u.H:ℚ)^r by exact_mod_cast hc.trans hn.le)
      hp' (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
  have hdq : (d.natAbs:ℚ) * q.natAbs ≤ 7 * (2^20 * (u.J:ℚ)^r) := by
    rw [show (q.natAbs:ℚ)=|(q:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    exact mul_le_mul (by exact_mod_cast hd) (hq'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hQ hq _) (by positivity))) (abs_nonneg _) (by norm_num)
  have ht : (d.natAbs:ℚ)*q.natAbs + (c.natAbs:ℚ)*p.natAbs < 2^40*(u.J:ℚ)^r := by
    have hj : 0 < (u.J:ℚ)^r := by positivity
    linarith
  rw [sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans_lt ?_
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul]
  exact_mod_cast ht

theorem scaled_left {r A m N j : ℕ} {Y Z : ℚ} (hY : 1 ≤ Y) (hZ : 0 ≤ Z)
    (hj : j ≤ m*r+1) (hu : 7/5*Y ≤ (2:ℚ)^20) :
    (7/5:ℚ)^(A*r+1) * Y^j * Z^(N*r) ≤
      2^20 * ((7/5:ℚ)^A * Y^m * Z^N)^r := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hY hj) (by positivity)) (by positivity)).trans ?_
  rw [pow_succ,pow_succ,pow_mul _ A,pow_mul _ m,pow_mul _ N,mul_pow,mul_pow]
  calc
    _ = 7/5*Y*((((7/5:ℚ)^A)^r * (Y^m)^r) * (Z^N)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by have hy : 0 < Y := lt_of_lt_of_le zero_lt_one hY; positivity)

end Erdos699.Peaks.Eight.AP
