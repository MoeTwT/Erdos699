module

public import Erdos699.EightOffsetWheel
public import Erdos699.EightGrowth
import Erdos699.EightEarlyGridBounds
import Erdos699.EightEarlyCoincident

/-!
# Two signed products at the repeated placement

The interpolation lower bound and one two-prime Padé inequality force
one of two asymmetric products to exceed n^203. The weights on the
outer positions are 40 and 100, in either order. This is a necessary
condition and uses no external height inequality.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

private theorem signed_lower {n u v : ℕ} (hn : 1 < n)
    (hl : 203*1000000 < u*low 9 1000000 n 2 + 100*low 9 1000000 n 3 +
      100*low 9 1000000 n 5 + v*low 9 1000000 n 7) :
    n^203 < top n 9 2 ^ u * top n 9 3 ^ 100 * top n 9 5 ^ 100 * top n 9 7 ^ v := by
  have one (p r : ℕ) (hp : 0 < p) :
      n^(r*low 9 1000000 n p) ≤ (top n 9 p ^ r)^1000000 := by
    rw [Nat.mul_comm, pow_mul, ← pow_mul (top n 9 p), Nat.mul_comm r, pow_mul (top n 9 p)]
    exact Nat.pow_le_pow_left (low_pow 9 1000000 n hp) r
  apply (Nat.pow_lt_pow_iff_left (by decide : 1000000 ≠ 0)).mp
  rw [← pow_mul, mul_pow, mul_pow, mul_pow]
  apply lt_of_lt_of_le (Nat.pow_lt_pow_right hn hl)
  rw [pow_add, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (one 2 u (by decide))
    (one 3 100 (by decide))) (one 5 100 (by decide))) (one 7 v (by decide))

theorem signed_peaks {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    n^203 < top n 9 2 ^ 40 * top n 9 3 ^ 100 * top n 9 5 ^ 100 * top n 9 7 ^ 100 ∨
    n^203 < top n 9 2 ^ 100 * top n 9 3 ^ 100 * top n 9 5 ^ 100 * top n 9 7 ^ 40 := by
  have hl := growth_sum hij hj hbad
  simp only [levels, Quad.pack, Quad.sum] at hl
  have he := Grid.edge (p:=2) (q:=7) (u:=734080) (v:=696629) (large hij hj hbad)
    (by omega) (by decide) (by decide) (by decide +kernel)
  rcases he with h|h
  · exact .inl (signed_lower (by omega) (by omega))
  · exact .inr (signed_lower (by omega) (by omega))

/-- Here 2 and 7 belong to the outer terms of three consecutive integers.
The two middle prime powers both divide the middle term. -/
theorem repeated_signed_peaks {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    ∃ a b c d : ℕ, 2^a ∣ n-2 ∧ 3^b ∣ n-1 ∧ 5^c ∣ n-1 ∧ 7^d ∣ n ∧
      (n^203 < (2^a)^40 * (3^b)^100 * (5^c)^100 * (7^d)^100 ∨
       n^203 < (2^a)^100 * (3^b)^100 * (5^c)^100 * (7^d)^40) := by
  have h := repeated_residues hij hj hbad hr le_rfl (by decide)
  have term (p s : ℕ) (hp : p ∈ indices 8) (he : n % p^3 = s) : top n 9 p ∣ n-s := by
    obtain ⟨ht,hd⟩ := stable_small hij hj hbad hp
    rw [he] at ht hd
    exact ninth_dvd hij hj hbad hp (by omega) hd
  exact ⟨depth n 9 2,depth n 9 3,depth n 9 5,depth n 9 7,
    term 2 2 (by decide) (congrArg Quad.a h),term 3 1 (by decide) (congrArg Quad.b h),
    term 5 1 (by decide) (congrArg Quad.c h),term 7 0 (by decide) (congrArg Quad.d h),
    signed_peaks hij hj hbad⟩

end Erdos699.Peaks.Eight
