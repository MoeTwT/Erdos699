module

public import Erdos699.SevenFourHeight
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Binomial saving for the second four-point form

When k ≥ 6(B+1), the decay of the half-integral binomial coefficient
pays for the factor k.choose (B+1) after changing 82 to 83.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Finset

private theorem neg_bound (j : ℕ) : |Ring.choose (-1/2 : ℚ) j| ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Ring.choose_smul_choose (-1/2 : ℚ) (Nat.le_succ j)
    rw [nsmul_eq_mul, show j.succ-j = 1 by omega, Ring.choose_one_right,
      ← Nat.choose_symm (Nat.le_succ j), show j.succ-j = 1 by omega, Nat.choose_one_right,
      Nat.cast_succ] at h
    have hj : 0 ≤ (j : ℚ) := by positivity
    have h1 : |(-1/2 : ℚ)-j| ≤ (j : ℚ)+1 := abs_le.mpr ⟨by linarith, by linarith⟩
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < j+1)
    rw [← abs_of_nonneg (show (0 : ℚ) ≤ j+1 by positivity), ← abs_mul, h, abs_mul,
      abs_of_nonneg (show (0 : ℚ) ≤ j+1 by positivity), mul_comm ((j : ℚ)+1)]
    exact mul_le_mul ih h1 (abs_nonneg _) (by norm_num)

theorem choose_tail {B t : ℕ} (ht : B+1 ≤ t) :
    (t.choose (B+1) : ℚ) * |Ring.choose (half B) t| ≤ 1 := by
  have hh := Ring.choose_smul_choose (half B) ht
  rw [nsmul_eq_mul, show half B - ((B+1 : ℕ) : ℚ) = -1/2 by unfold half; push_cast; ring] at hh
  have h1 : |Ring.choose (half B) (B+1)| ≤ 1 := by
    simpa using choose_half_le (A:=B) (j:=B+1) le_rfl
  rw [← abs_of_nonneg (show (0 : ℚ) ≤ t.choose (B+1) by positivity), ← abs_mul, hh, abs_mul]
  simpa using mul_le_mul h1 (neg_bound (t-(B+1))) (abs_nonneg _) (by norm_num)

private theorem choose_growth {B k t : ℕ} (ht : 2*(B+1) ≤ t) (hk : t ≤ k) :
    k.choose (B+1) ≤ 2^(k-t) * t.choose (B+1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h : k.choose B ≤ k.choose (B+1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    rw [show k+1-t = (k-t)+1 by omega, pow_succ', mul_assoc, two_mul, Nat.choose_succ_succ]
    exact Nat.add_le_add (h.trans ih) ih

private theorem sparse_row {B k : ℕ} (hk : 6*(B+1) ≤ k) :
    k.choose (B+1) ≤ 2^(k-2*(B+1)) := by
  let b := B+1
  have h : (6*b).choose b * 5^(5*b) ≤ 6^(6*b) := by
    rw [show (6 : ℕ) = 1+5 by decide]
    have hb := single_le_sum (f:=fun i => (1 : ℕ)^i * 5^(6*b-i) * (6*b).choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : b < 6*b+1))
    have hs := add_pow (1 : ℕ) 5 (6*b)
    simp only [Nat.cast_id] at hs
    rw [← hs, one_pow, one_mul, show 6*b-b = 5*b by omega, mul_comm] at hb
    exact hb
  have hd : (6*b).choose b ≤ 2^(4*b) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 5^(5*b))
    refine h.trans ?_
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  refine (choose_growth (B:=B) (t:=6*b) (by unfold b; omega) hk).trans ?_
  refine (Nat.mul_le_mul_left _ hd).trans_eq ?_
  rw [← pow_add, show k-6*b+4*b = k-2*(B+1) by unfold b; omega]

theorem choose_drop {B k j : ℕ} (hk : 6*(B+1) ≤ k) (hj : j ≤ k) :
    (k.choose (B+1) : ℚ) * |Ring.choose (half B) (k-j)| ≤ 2^j := by
  by_cases h : 2*(B+1) ≤ k-j
  · have hc : (k.choose (B+1) : ℚ) ≤ 2^j * ((k-j).choose (B+1) : ℚ) := by
      have h1 := choose_growth h (Nat.sub_le k j)
      rw [show k-(k-j) = j by omega] at h1
      exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (choose_tail (by omega))
  have hs : (k.choose (B+1) : ℚ) ≤ 2^(k-2*(B+1)) := by exact_mod_cast sparse_row hk
  by_cases ht : B+1 ≤ k-j
  · have h1 : |Ring.choose (half B) (k-j)| ≤ 1 := by
      have h2 : (1 : ℚ) ≤ (k-j).choose (B+1) := by exact_mod_cast Nat.choose_pos ht
      exact (le_mul_of_one_le_left (abs_nonneg _) h2).trans (choose_tail ht)
    refine (mul_le_of_le_one_right (by positivity) h1).trans (hs.trans ?_)
    gcongr
    · norm_num
    · omega
  refine (mul_le_mul hs (choose_half_bound _ _) (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  gcongr
  · norm_num
  · omega

theorem Q_sharp {A B k : ℕ} (hk : k ≤ A) (hb : 6*(B+1) ≤ k) :
    (k.choose (B+1) : ℚ) * |Q A B k| ≤ 9^(2*A+1) * (83/81 : ℚ)^(A+1) := by
  unfold Q
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  let f (j : ℕ) := (2/81 : ℚ)^j * ((A+1).choose j : ℚ)
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (k+1), (9 : ℚ)^(2*A+1) * f j := by
      refine sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 9^(2*A+1-2*j)),
        ← mul_assoc, mul_left_comm (k.choose (B+1) : ℚ)]
      calc
        _ ≤ ((A+1).choose j : ℚ) * 2^j * 9^(2*A+1-2*j) := by
          gcongr
          · exact choose_half_le (by omega)
          · exact choose_drop hb hjk
        _ = _ := by
          have h : (9 : ℚ)^(2*A+1) = 9^(2*A+1-2*j) * 81^j := by
            rw [show (81 : ℚ) = 9^2 by norm_num, ← pow_mul, ← pow_add,
              Nat.sub_add_cancel (by omega)]
          unfold f
          rw [h, div_pow]
          field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs : (∑ j ∈ range (k+1), f j) ≤ ∑ j ∈ range (A+1+1), f j := by
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => by
          unfold f
          positivity
      apply hs.trans_eq
      rw [show (83/81 : ℚ) = 2/81 + 1 by norm_num, add_pow]
      simp [f]

theorem choose_blocks (a b r : ℕ) : (a.choose b)^r ≤ (a*r).choose (b*r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ, Nat.add_choose_eq]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    exact single_le_sum (f:=fun ij : ℕ×ℕ => (a*r).choose ij.1 * a.choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (b*r,b) ∈ antidiagonal (b*r+b) from mem_antidiagonal.mpr rfl)

end Erdos699.Seven.Four
