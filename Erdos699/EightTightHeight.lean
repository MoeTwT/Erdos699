module

public import Erdos699.EightAPWeighted
public import Erdos699.SevenFourSharpQ
import all Erdos699.EightAPWeighted

/-!
# A weighted binomial tail bound for the two odd-seed forms
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Tight
open Finset Polynomial Erdos699.Seven.Four
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem bound_series (k m : ℕ) {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) :
    ∑ i ∈ range (m+1), x^i * ((k+i).choose i : ℚ) ≤ (1 / (1-x))^(k+1) := by
  let T (a b : ℕ) := ∑ i ∈ range (b+1), x^i * ((a+i).choose i : ℚ)
  have h0 : 0 < 1-x := by linarith
  have step (a b : ℕ) : T a (b+1) = T a b + x^(b+1)*((a+(b+1)).choose (b+1) : ℚ) := by
    unfold T
    rw [sum_range_succ]
  have ge (b : ℕ) : (1-x)*T 0 b = 1-x^(b+1) := by
    induction b with
    | zero => simp [T]
    | succ b ih =>
      rw [step, mul_add, ih, Nat.zero_add, Nat.choose_self, Nat.cast_one, pow_succ _ (b+1)]
      ring
  have recu (a b : ℕ) : (1-x)*T (a+1) b =
      T a b - x^(b+1)*((a+1+b).choose b : ℚ) := by
    induction b with
    | zero => simp [T]
    | succ b ih =>
      rw [step, step a, mul_add, ih, pow_succ _ (b+1),
          show a+1+(b+1)=a+(b+1)+1 by omega, Nat.choose_succ_succ, Nat.cast_add,
          show a+1+b=a+(b+1) by omega]
      ring
  change T k m ≤ _
  induction k with
  | zero =>
    rw [pow_one, le_div_iff₀ h0, mul_comm, ge]
    exact sub_le_self _ (by positivity)
  | succ k ih =>
    rw [pow_succ _ (k+1), ← mul_div_assoc, mul_one, le_div_iff₀ h0, mul_comm, recu]
    exact (sub_le_self _ (by positivity)).trans ih

theorem weighted_form {a b D W t : ℚ} {n k : ℕ}
    (he : a+b = ((n+k : ℕ):ℚ)) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (ht : 0 ≤ t) (ht' : t < 80)
    (hc : ∀ i ≤ n, D * |Ring.choose a (n-i)| ≤ W * t^i) :
    D * |(F a b n).eval ((81-1)/4)| ≤ W*80^n*(1/(1-t/80))^(k+1) := by
  rw [eval_expand he (Nat.le_add_right n k)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hD).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (bound_series k n (show 0 ≤ t/80 by positivity) (by linarith)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show n+k-(n-i)=k+i by omega, abs_mul, abs_mul,
    show (81:ℚ)-1=80 by norm_num,
    abs_of_nonneg (by positivity : (0:ℚ) ≤ 80^(n-i)),
    abs_of_nonneg (by positivity : (0:ℚ) ≤ ((k+i).choose i:ℚ)),
    ← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc i h) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_sub₀ _ (by norm_num) h, div_pow]
  ring

end Erdos699.Peaks.Eight.AP.Tight
