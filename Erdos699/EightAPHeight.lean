module

public import Erdos699.EightAPForms

/-!
# Height estimates for the forms at 64

Expand about 1 and bound each shifted binomial by a term of
`(1 + 1/64)^N`. In the second form the negative half-integral
coefficient is bounded by an ordinary binomial with upper index at
most `D + k`.
-/

@[expose] public section
noncomputable section

namespace Erdos699.Peaks.Eight.AP
open Finset Polynomial Erdos699.Seven.Four

private theorem weight {i m : ℕ} (hi : i ≤ m) :
    (63:ℚ)^(m-i) ≤ 64^m * (1/64)^i := by
  calc
    _ ≤ (64:ℚ)^(m-i) := by gcongr; norm_num
    _ = _ := by rw [one_div,inv_pow,pow_sub₀ 64 (by norm_num) hi]

private theorem eval_expand {a b : ℚ} {m N : ℕ}
    (he : a+b = (N:ℚ)) (hm : m ≤ N) :
    (F a b m).eval (63/4) =
      ∑ i ∈ range (m+1), Ring.choose a (m-i) * 63^(m-i) *
        ((N-(m-i)).choose i : ℚ) := by
  rw [F_formula,eval_finsetSum,← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ m := by have := mem_range.mp hi; omega
  rw [show m+1-1-i=m-i by omega,eval_mul,eval_C,eval_pow,eval_X,he,
    ← Nat.cast_sub (by omega : m-i ≤ N),Ring.choose_natCast,
    show m-(m-i)=i by omega,show (63:ℚ)=4*(63/4) by norm_num,mul_pow]
  ring

private theorem eval_height {a b L : ℚ} {m N : ℕ}
    (he : a+b = (N:ℚ)) (hm : m ≤ N) (hl : 0 ≤ L)
    (hc : ∀ j, j ≤ m → |Ring.choose a j| ≤ L) :
    |(F a b m).eval (63/4)| ≤ L * 64^m * (65/64)^N := by
  rw [eval_expand he hm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (m+1), L * 64^m * ((1/64:ℚ)^i * N.choose i) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ m := by have := mem_range.mp hi; omega
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ 63^(m-i)),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ ((N-(m-i)).choose i : ℚ))]
      calc
        _ ≤ L * (64^m * (1/64:ℚ)^i) * (N.choose i : ℚ) := by
          exact mul_le_mul (mul_le_mul (hc _ (Nat.sub_le ..)) (weight h) (by positivity) hl)
            (by exact_mod_cast Nat.choose_le_choose i (Nat.sub_le N (m-i))) (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ ∑ i ∈ range (N+1), L * 64^m * ((1/64:ℚ)^i * N.choose i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    _ = _ := by
      rw [← Finset.mul_sum,show (65/64:ℚ)=1/64+1 by norm_num,add_pow]
      simp

theorem form_height {A D m k : ℕ} (hD : 1 ≤ D) (he : A = m+k+D) :
    |(form (half_int A) (neg_int hD) m : ℚ)| ≤
      2^(A+8*m+1) * (65/64)^(m+k) := by
  have hab : half A + -half D = ((m+k : ℕ) : ℚ) := by
    unfold half
    rw [he]
    push_cast
    ring
  have ht := eval_height hab (by omega : m ≤ m+k)
    (by positivity : (0:ℚ) ≤ 2^(A+1)) (fun j hj =>
      (choose_half_le (A:=A) (by omega : j ≤ A+1)).trans
        (by exact_mod_cast Nat.choose_le_two_pow (A+1) j))
  rw [form_eq,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ 4^m)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℚ) ≤ 4^m)).trans_eq ?_
  rw [show A+8*m+1=A+1+8*m by omega, pow_add _ (A+1),pow_mul,show (2:ℚ)^8=4*64 by norm_num,mul_pow]
  ring

private theorem abs_neg_choice {D j k : ℕ} (hD : 1 ≤ D) (hj : j ≤ k) :
    |Ring.choose (-half D) j| ≤ (2:ℚ)^(D+k) := by
  have he : |Ring.choose (-half D) j| = |Ring.choose (half (D+j-1)) j| := by
    rcases neg_choice hD j with h | h <;> simp only [h, abs_neg]
  rw [he]
  refine (choose_half_bound _ _).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem other_height {A D m k E : ℕ} (hD : 1 ≤ D) (he : A = m+k+D)
    (hs : 2*k+E = 2*m+3*(2*(A-k)+1)) :
    |((2^E * form (neg_int hD) (half_int A) k : ℤ) : ℚ)| ≤
      2^(7*A+m+3) * (65/64)^(m+k) := by
  have hab : -half D + half A = ((m+k : ℕ) : ℚ) := by
    unfold half
    rw [he]
    push_cast
    ring
  have ht := eval_height hab (by omega : k ≤ m+k)
    (by positivity : (0:ℚ) ≤ 2^(D+k)) (fun _ hj => abs_neg_choice hD hj)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,form_eq,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : (0:ℚ) ≤ 4^k), abs_of_nonneg (by positivity : (0:ℚ) ≤ 2^E)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : (0:ℚ) ≤ 4^k)) (by positivity : (0:ℚ) ≤ 2^E)).trans_eq ?_
  rw [show (4:ℚ) = 2^2 by norm_num,show (64:ℚ) = 2^6 by norm_num,← pow_mul,← pow_mul,
    show 7*A+m+3=E+(2*k+(D+k+6*k)) by omega,pow_add _ E,pow_add _ (2*k),pow_add _ (D+k)]
  ring

end Erdos699.Peaks.Eight.AP
