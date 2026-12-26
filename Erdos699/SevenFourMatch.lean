module

public import Erdos699.SevenFourTable
public import Erdos699.SevenFourSeries

/-!
# Matching coefficients up to order m+k

For α+β=m+k, multiplying F(β,α,k) by the binomial expansion
of (1+4X)^(α−k) gives F(α,β,m) through degree m+k.
This identity supplies the two endpoint divisibilities and the
vanishing order of the determinant used to prove nonvanishing.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Seven.Four
open Finset Polynomial

theorem H_nat {u i : ℕ} (hi : i < u) : H u (i : ℚ) = line^i := by
  apply Polynomial.funext
  intro z
  simp only [H, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
    line, eval_add, eval_one, Ring.choose_natCast]
  rw [add_comm (1:ℚ), add_pow]
  calc
    _ = ∑ j ∈ range (i+1), ((i.choose j : ℚ) * 4^j) * z^j := by
      symm
      apply sum_subset (range_mono hi)
      intro j _ hj
      rw [mem_range] at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_pow]; ring

private theorem swap (a : ℚ) (i r : ℕ) :
    Ring.choose a i * Ring.choose (a-i) r =
      Ring.choose a r * Ring.choose (a-r) i := by
  have hi := Ring.choose_smul_choose a (Nat.le_add_right i r)
  have hr := Ring.choose_smul_choose a (Nat.le_add_left r i)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_of_eq_add (rfl : i+r = i+r)] at hi
  rw [Nat.add_sub_cancel] at hr
  exact hi.symm.trans hr

theorem coeff_product {u k r : ℕ} (hk : k < u) (hr : r < u) (a b : ℚ) :
    (H u (a-k) * F b a k).coeff r =
      Ring.choose a r * 4^r * Ring.choose (a+b-r) k := by
  rw [F, ← sum_range_reflect, mul_sum, finsetSum_coeff,
    show a+b-r = (a-r)+b by ring, Ring.add_choose_eq _ (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hil : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show k+1-1-i = k-i by omega, show k-(k-i) = i by omega, mul_left_comm,
    coeff_C_mul, ← H_nat (show k-i < u by omega), coeff_H_mul hr,
    Nat.cast_sub hil, show a-k+(k-i) = a-i by ring]
  dsimp
  calc
    _ = Ring.choose b (k-i) * (Ring.choose a i * Ring.choose (a-i) r) * 4^r := by ring
    _ = _ := by rw [swap]; ring

theorem match_order {u m k : ℕ} {a b : ℚ} (he : a+b = ((m+k : ℕ) : ℚ))
    (hu : m+k < u) :
    X^(m+k+1) ∣ F a b m - H u (a-k) * F b a k := by
  rw [X_pow_dvd_iff]
  intro r hr
  rw [coeff_sub, sub_eq_zero, F_coeff, coeff_product (by omega) (by omega),
    he, ← Nat.cast_sub (by omega : r ≤ m+k), Ring.choose_natCast, Ring.choose_natCast]
  split
  · rw [Nat.choose_symm_of_eq_add (show m+k-r = (m-r)+k by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m+k-r < k)]
    simp

theorem F_int {A B l : ℕ} (hl : l ≤ A+B+1) (i : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (F (half A) (half B) l).coeff i := by
  rw [F_coeff]
  split
  next h =>
    rw [half_sum, ← Nat.cast_sub (h.trans hl), Ring.choose_natCast]
    obtain ⟨z,hz⟩ := half_int A i
    exact ⟨z * ((A+B+1-i).choose (l-i) : ℤ), by push_cast; rw [hz]⟩
  · exact ⟨0, by simp⟩

end Erdos699.Seven.Four
