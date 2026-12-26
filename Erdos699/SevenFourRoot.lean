module

public import Erdos699.SevenFourSeries
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Prime.Lemmas

/-!
# Square roots at the two endpoints

At 20 the truncated binomial series is congruent to 1 modulo 20,
whereas the odd power of 9 is congruent to 9. Thus their sum
contains exactly one factor of 2 and their difference is prime to 5.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Finset Polynomial

theorem coeff_int_mul {p q : ℚ[X]}
    (hp : ∀ i, ∃ z : ℤ, (z : ℚ) = p.coeff i)
    (hq : ∀ i, ∃ z : ℤ, (z : ℚ) = q.coeff i)
    (i : ℕ) : ∃ z : ℤ, (z : ℚ) = (p * q).coeff i := by
  refine ⟨∑ ij ∈ antidiagonal i, (hp ij.1).choose * (hq ij.2).choose, ?_⟩
  rw [Int.cast_sum, coeff_mul]
  refine sum_congr rfl fun ij _ => ?_
  rw [Int.cast_mul, (hp ij.1).choose_spec, (hq ij.2).choose_spec]

theorem coeff_int_sub {p q : ℚ[X]}
    (hp : ∀ i, ∃ z : ℤ, (z : ℚ) = p.coeff i)
    (hq : ∀ i, ∃ z : ℤ, (z : ℚ) = q.coeff i)
    (i : ℕ) : ∃ z : ℤ, (z : ℚ) = (p - q).coeff i := by
  obtain ⟨x,hx⟩ := hp i
  obtain ⟨y,hy⟩ := hq i
  exact ⟨x-y, by rw [Int.cast_sub, hx, hy, coeff_sub]⟩

private theorem nat_int (u d i : ℕ) : ∃ z : ℤ, (z : ℚ) = (H u (d : ℚ)).coeff i := by
  rw [coeff_H_all]
  split
  · exact ⟨(d.choose i : ℤ) * 4^i, by rw [Ring.choose_natCast]; push_cast; rfl⟩
  · exact ⟨0, by simp⟩

private theorem nat_eval {u d : ℕ} (hd : d < u) :
    (H u (d : ℚ)).eval 20 = 81^d := by
  rw [H, eval_finsetSum, show (81 : ℚ) = 80+1 by norm_num, add_pow]
  calc
    _ = ∑ j ∈ range u, (80 : ℚ)^j * 1^(d-j) * d.choose j := by
      refine sum_congr rfl fun j _ => ?_
      rw [Ring.choose_natCast, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        show (80 : ℚ) = 4*20 by norm_num, mul_pow]
      ring
    _ = _ := by
      symm
      refine sum_subset (range_mono hd) fun j _ hj => ?_
      rw [mem_range] at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : d < j)]

private theorem H_one (A u : ℕ) :
    ∃ z : ℤ, (H (u+1) (half A)).eval 20 = 1 + 20*(z : ℚ) := by
  have hd : (X : ℚ[X])^1 ∣ H (u+1) (half A) - 1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [coeff_sub, coeff_H (by omega : 0 < u+1)]
    simp
  have h1 (i : ℕ) : ∃ z : ℤ, (z : ℚ) = (1 : ℚ[X]).coeff i := by
    rw [coeff_one]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨z,hz⟩ := eval_dvd hd (coeff_int_sub (H_int _ _) h1)
  rw [pow_one, eval_sub, eval_one] at hz
  exact ⟨z, by rw [mul_comm 20, hz]; ring⟩

private theorem H_square (A u : ℕ) :
    ∃ z : ℤ, (z : ℚ) * 20^(u+1) = (H (u+1) (half A)).eval 20 ^ 2 - 81^(2*A+1) := by
  let d := 2*A+1
  let v := u+d+1
  let p := H (u+1) (half A)
  have hd : (X : ℚ[X])^(u+1) ∣ p*p - H v (d : ℚ) := by
    rw [X_pow_dvd_iff]
    intro i hi
    have hiv : i < v := by unfold v; omega
    have he : half A + half A = (d : ℚ) := by unfold d half; push_cast; ring
    unfold p
    rw [coeff_sub, coeff_H_mul hi, coeff_H hiv, he, sub_self]
  obtain ⟨z,hz⟩ := eval_dvd hd
    (coeff_int_sub (coeff_int_mul (H_int _ _) (H_int _ _)) (nat_int _ _))
  rw [eval_sub, eval_mul, ← pow_two, nat_eval (by unfold v; omega : d < v)] at hz
  exact ⟨z,hz⟩

private theorem ninth (A : ℕ) : ∃ z : ℤ, (9 : ℤ)^(2*A+1) = 9+20*z := by
  induction A with
  | zero => exact ⟨0, by norm_num⟩
  | succ A ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨81*z+36, by rw [show 2*(A+1)+1 = 2*A+1+2 by omega, pow_add, hz]; ring⟩

private theorem lift {u : ℕ} {h r : ℤ}
    (hs : (20 : ℤ)^(u+1) ∣ h^2-r^2)
    (ha : ∃ y : ℤ, h = 1+20*y) (hb : ∃ y : ℤ, r = 9+20*y) :
    (4 : ℤ)^u ∣ h-r ∧ (5 : ℤ)^u ∣ h+r := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  rw [show h^2-r^2 = (h-r)*(h+r) by ring] at hs
  constructor
  · let a := 5 + 10*(v+w)
    have he : h+r = 2*a := by unfold a; omega
    have h2 : (2 : ℤ)*4^u ∣ (20 : ℤ)^(u+1) := by
      rw [pow_succ', show (20 : ℤ) = 4*5 by norm_num, mul_pow]
      exact mul_dvd_mul (by decide) (dvd_mul_right _ _)
    have hm := h2.trans hs
    rw [he, mul_left_comm, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hm
    have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hna : ¬(2 : ℤ) ∣ a := by unfold a; omega
    rw [show (4 : ℤ) = 2^2 by norm_num, ← pow_mul] at hm ⊢
    exact hp.pow_dvd_of_dvd_mul_right _ hna hm
  · have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
    have hn : ¬(5 : ℤ) ∣ h-r := by omega
    have h5 : (5 : ℤ)^u ∣ 20^(u+1) :=
      (pow_dvd_pow 5 (by omega : u ≤ u+1)).trans (pow_dvd_pow_of_dvd (by decide) _)
    exact hp.pow_dvd_of_dvd_mul_left _ hn (h5.trans hs)

theorem H_mod {u : ℕ} (_hu : 2 ≤ u) (A : ℕ) :
    ∃ h : ℤ, (h : ℚ) = (H (u+1) (half A)).eval 20 ∧
      (4 : ℤ)^u ∣ h - 9^(2*A+1) ∧ (5 : ℤ)^u ∣ h + 9^(2*A+1) := by
  obtain ⟨z,hz⟩ := H_one A u
  let h : ℤ := 1+20*z
  have hh : (h : ℚ) = (H (u+1) (half A)).eval 20 := by unfold h; rw [hz]; push_cast; rfl
  refine ⟨h,hh,lift ?_ ⟨z,rfl⟩ (ninth A)⟩
  obtain ⟨t,ht⟩ := H_square A u
  refine ⟨t, ?_⟩
  rw [← hh, show (81 : ℚ) = 9^2 by norm_num, ← pow_mul, Nat.mul_comm 2 (2*A+1),
    pow_mul, mul_comm (t : ℚ)] at ht
  exact_mod_cast ht.symm

end Erdos699.Seven.Four
