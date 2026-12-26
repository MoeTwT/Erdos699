module

public import Erdos699.SevenFourCoefficients
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.Positivity

/-!
# Integral truncations of half-integral binomial series

The coefficients of (1+4X)^(-1/2) are signed central binomial
coefficients. Pascal's identity raises the exponent by whole steps.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Finset Polynomial

noncomputable def H (u : ℕ) (a : ℚ) : ℚ[X] :=
  ∑ i ∈ range u, C (Ring.choose a i * 4^i) * X^i

theorem coeff_H_all (u r : ℕ) (a : ℚ) :
    (H u a).coeff r = if r < u then Ring.choose a r * 4^r else 0 := by
  simp only [H, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]

theorem coeff_H {u r : ℕ} (hr : r < u) (a : ℚ) :
    (H u a).coeff r = Ring.choose a r * 4^r := by
  rw [coeff_H_all, ite_eq_left hr]

theorem coeff_H_mul {u r : ℕ} (hr : r < u) (a b : ℚ) :
    (H u a * H u b).coeff r = Ring.choose (a+b) r * 4^r := by
  rw [coeff_mul, Ring.add_choose_eq r (Commute.all _ _), sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he : ij.1 + ij.2 = r := mem_antidiagonal.mp hij
  rw [coeff_H (by omega : ij.1 < u), coeff_H (by omega : ij.2 < u),
    ← he, pow_add]
  ring

private theorem neg_half (i : ℕ) :
    Ring.choose (-1/2 : ℚ) i * 4^i = (-1 : ℚ)^i * i.centralBinom := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := Ring.choose_smul_choose (-1/2 : ℚ) (Nat.le_succ i)
    rw [nsmul_eq_mul, show i.succ-i = 1 by omega, Ring.choose_one_right,
      ← Nat.choose_symm (Nat.le_succ i), show i.succ-i = 1 by omega, Nat.choose_one_right,
      Nat.cast_succ] at h
    have hc : ((i : ℚ)+1) * (i+1).centralBinom = 2 * (2*(i : ℚ)+1) * i.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ i
    apply mul_left_cancel₀ (by positivity : (i : ℚ)+1 ≠ 0)
    rw [← mul_assoc, h, pow_succ, pow_succ]
    calc
      _ = (Ring.choose (-1/2 : ℚ) i * 4^i) * (-(2 * (2*(i : ℚ)+1))) := by ring
      _ = (-1 : ℚ)^i * (-1) * (((i : ℚ)+1) * (i+1).centralBinom) := by rw [ih, hc]; ring
      _ = _ := by ring

private theorem raise_int (a : ℚ)
    (ha : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = Ring.choose a i * 4^i) (i : ℕ) :
    ∃ z : ℤ, (z : ℚ) = Ring.choose (a+1) i * 4^i := by
  cases i with
  | zero => exact ⟨1, by simp⟩
  | succ i =>
    obtain ⟨x,hx⟩ := ha i
    obtain ⟨y,hy⟩ := ha (i+1)
    refine ⟨4*x+y, ?_⟩
    push_cast
    rw [hx, hy, Ring.choose_succ_succ, pow_succ]
    ring

theorem half_int (A i : ℕ) : ∃ z : ℤ, (z : ℚ) = Ring.choose (half A) i * 4^i := by
  induction A generalizing i with
  | zero =>
    rw [show half 0 = (-1/2 : ℚ)+1 by norm_num [half]]
    apply raise_int
    intro j
    refine ⟨(-1 : ℤ)^j * j.centralBinom, ?_⟩
    push_cast
    exact (neg_half j).symm
  | succ A ih =>
    rw [show half (A+1) = half A + 1 by unfold half; push_cast; ring]
    exact raise_int _ ih i

theorem H_int (u A i : ℕ) : ∃ z : ℤ, (z : ℚ) = (H u (half A)).coeff i := by
  rw [coeff_H_all]
  split
  · exact half_int A i
  · exact ⟨0, by simp⟩

theorem eval_dvd {p : ℚ[X]} {u : ℕ} (hd : X^u ∣ p)
    (hi : ∀ i, ∃ z : ℤ, (z : ℚ) = p.coeff i) :
    ∃ z : ℤ, (z : ℚ) * (20 : ℚ)^u = p.eval 20 := by
  obtain ⟨q,rfl⟩ := hd
  have hq (i : ℕ) : ∃ z : ℤ, (z : ℚ) = q.coeff i := by
    simpa only [coeff_X_pow_mul] using hi (i+u)
  let f (i : ℕ) : ℤ := (hq i).choose
  refine ⟨∑ i ∈ range (q.natDegree+1), f i * (20 : ℤ)^i, ?_⟩
  rw [eval_mul, eval_pow, eval_X, eval_eq_sum_range, mul_comm ((20 : ℚ)^u)]
  congr 1
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [show (f i : ℚ) = q.coeff i from (hq i).choose_spec]

end Erdos699.Seven.Four
