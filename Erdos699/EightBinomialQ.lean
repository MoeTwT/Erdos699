module

public import Erdos699.EightAPThinHeight
import Mathlib.Tactic.LinearCombination

/-!
# A weighted estimate for the second arithmetic-progression form

After a reversal and a sign change, the first N+1 coefficients are
nonnegative. A finite binomial transform then bounds any one of them by
a single ordinary binomial expansion.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.BinomialQ
open Finset Erdos699.Seven.Four

set_option Elab.async false
set_option maxHeartbeats 3000000

private def g (a x : ℚ) (j : ℕ) : ℚ := Ring.choose a j * (-x)^j

private def q (a b x : ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ range (j+1), g a x i * g b 1 (j-i)

private def u (a b x : ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ range (j+1), (i:ℚ) * (g a x i * g b 1 (j-i))

private theorem step (a x : ℚ) (j : ℕ) :
    ((j:ℚ)+1) * g a x (j+1) = -x * (a-j) * g a x j := by
  have h := Ring.choose_smul_choose a (Nat.le_succ j)
  rw [nsmul_eq_mul, show j.succ-j = 1 by omega, Ring.choose_one_right,
    ← Nat.choose_symm (Nat.le_succ j), show j.succ-j = 1 by omega, Nat.choose_one_right,
    Nat.cast_succ] at h
  unfold g
  rw [← mul_assoc,h,pow_succ]
  ring

private theorem first (a b x : ℚ) (j : ℕ) :
    u a b x (j+1) = -x * (a*q a b x j - u a b x j) := by
  unfold u q
  rw [sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul,
    add_zero]
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,step]
  ring

private theorem second (a b x : ℚ) (j : ℕ) :
    ((j:ℚ)+1)*q a b x (j+1) - u a b x (j+1) =
      -(b-j)*q a b x j - u a b x j := by
  unfold u q
  rw [mul_sum, ← sum_sub_distrib, sum_range_succ, Nat.cast_add, Nat.cast_one, sub_self, add_zero,
      mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show j+1-i = j-i+1 by omega]
  have h := step b 1 (j-i)
  rw [Nat.cast_sub hij] at h
  linear_combination g a x i * h

private theorem recurrence (a b x : ℚ) (j : ℕ) :
    ((j:ℚ)+2)*q a b x (j+2) =
      (-a*x-b+(1+x)*((j:ℚ)+1))*q a b x (j+1) + x*(a+b-j)*q a b x j := by
  have h := second a b x (j+1)
  rw [Nat.cast_add,Nat.cast_one] at h
  linear_combination h + first a b x (j+1) - x * second a b x j - first a b x j

private theorem nonneg {a b x : ℚ} {N : ℕ} (he : a+b = (N:ℚ)) (hx : 0 ≤ x)
    (ha : a*x+b ≤ 0) : ∀ j : ℕ, j ≤ N → 0 ≤ q a b x j
  | 0, _ => by simp [q,g]
  | 1, _ => by
    simp only [q,g,Finset.sum_range_succ,Finset.sum_range_zero,Nat.sub_zero,
      Nat.sub_self,Ring.choose_zero_right,Ring.choose_one_right,pow_zero,pow_one]
    linarith
  | j+2, hj => by
    apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℚ) < j+2)
    rw [recurrence]
    have h : (j:ℚ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
    apply add_nonneg
    · exact mul_nonneg (add_nonneg (by linarith) (by positivity))
        (nonneg he hx ha (j+1) (by omega))
    · exact mul_nonneg (mul_nonneg hx (by rw [he]; exact sub_nonneg.mpr h))
        (nonneg he hx ha j (by omega))


private theorem expand {a b x : ℚ} {N j : ℕ} (he : a+b = (N:ℚ)) (hj : j ≤ N) :
    q a b x j = ∑ i ∈ range (j+1), Ring.choose a i * (1-x)^i *
      ((N-i).choose (j-i) : ℚ) * (-1)^(j-i) := by
  calc
    _ = (-1:ℚ)^j * ∑ i ∈ range (j+1), Ring.choose a i * (1+(x-1))^i *
          Ring.choose b (j-i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have h : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold g
      rw [show 1+(x-1)=x by ring,show -x=(-1)*x by ring,mul_pow,
          show (-1:ℚ)^j = (-1:ℚ)^i * (-1)^(j-i) by rw [← pow_add,Nat.add_sub_of_le h]]
      ring
    _ = _ := by
      rw [← translate,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have h : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [he,← Nat.cast_sub (h.trans hj),Ring.choose_natCast,
          show 1-x=(-1)*(x-1) by ring, mul_pow,
          show (-1:ℚ)^j = (-1:ℚ)^i * (-1)^(j-i) by rw [← pow_add,Nat.add_sub_of_le h]]
      ring

private theorem transform (c : ℕ → ℚ) (N : ℕ) (W : ℚ) :
    (∑ j ∈ range (N+1), (∑ i ∈ range (j+1),
      c i * ((N-i).choose (j-i) : ℚ) * (-1)^(j-i)) * W^j * (1+W)^(N-j)) =
      ∑ i ∈ range (N+1), c i * W^i := by
  let f (i j : ℕ) := c i * ((N-i).choose (j-i) : ℚ) * (-1)^(j-i) * W^j * (1+W)^(N-j)
  calc
    _ = ∑ j ∈ range (N+1), ∑ i ∈ range (N+1), if i ≤ j then f i j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have h : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [sum_mul,sum_mul]
      calc
        _ = ∑ i ∈ range (j+1), if i ≤ j then f i j else 0 := by
          refine sum_congr rfl fun i hi => ?_
          rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
        _ = _ := by
          refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
          rw [ite_eq_right (by rw [mem_range] at hi; omega)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have h : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
      have hz : ∑ j ∈ range i, (if i ≤ j then f i j else 0) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [ite_eq_right (Nat.not_le.mpr (mem_range.mp hj))]
      rw [← sum_range_add_sum_Ico (fun j => if i ≤ j then f i j else 0) (show i ≤ N+1 by omega),
          hz,zero_add,sum_Ico_eq_sum_range,show N+1-i=N-i+1 by omega]
      calc
        _ = c i * W^i * ((-W)+(1+W))^(N-i) := by
          rw [add_pow,mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [ite_eq_left (Nat.le_add_right i j)]
          unfold f
          rw [Nat.add_sub_cancel_left, Nat.sub_add_eq, pow_add, show -W=(-1)*W by ring, mul_pow]
          ring
        _ = _ := by rw [show -W+(1+W)=1 by ring, one_pow,mul_one]

private theorem weighted {a b x : ℚ} {N : ℕ} (he : a+b = (N:ℚ)) (W : ℚ) :
    (∑ j ∈ range (N+1), q a b x j * W^j * (1+W)^(N-j)) =
      ∑ i ∈ range (N+1), Ring.choose a i * ((1-x)*W)^i := by
  refine Eq.trans ?_ (Eq.trans (transform (fun i => Ring.choose a i * (1-x)^i) N W) ?_)
  · refine sum_congr rfl fun j hj => ?_
    rw [expand he (Nat.le_of_lt_succ (mem_range.mp hj))]
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_pow,mul_assoc]


private theorem upper {b x W : ℚ} {N A k : ℕ} (he : half A+b = (N:ℚ)) (hx : 0 ≤ x)
    (hx' : x ≤ 1) (hw : 0 ≤ W) (ha : half A*x+b ≤ 0) (hn : N ≤ A) (hk : k ≤ N) :
    q (half A) b x k * W^k * (1+W)^(N-k) ≤ (1+(1-x)*W)^(A+1) := by
  have hp := nonneg he hx ha
  have h0 := sub_nonneg.mpr hx'
  refine (single_le_sum
    (f:=fun j => q (half A) b x j * W^j * (1+W)^(N-j))
    (fun i hi => by have := hp i (Nat.le_of_lt_succ (mem_range.mp hi)); positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans ?_
  rw [weighted he,add_comm (1:ℚ),add_pow]
  simp only [one_pow,mul_one]
  calc
    _ ≤ ∑ i ∈ range (N+1), ((1-x)*W)^i * ((A+1).choose i : ℚ) := by
      refine sum_le_sum fun i hi => ?_
      have h : i ≤ A+1 := by have := mem_range.mp hi; omega
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (choose_half_le h)) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity

private theorem reverse (a b Y : ℚ) (k : ℕ) (hy : 0 < Y) :
    Y^k * q a b (1/Y) k = (-1)^k * (F b a k).eval ((Y-1)/4) := by
  rw [q, mul_sum,F_eval,show 1+4*((Y-1)/4)=Y by ring,
    ← sum_range_reflect (fun i => Ring.choose b i * Y^i * Ring.choose a (k-i)) (k+1),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hk : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show k+1-1-i=k-i by omega,show k-(k-i)=i by omega]
  unfold g
  have hz : Y^k * (-(1/Y))^i * (-1)^(k-i) = (-1)^k * Y^(k-i) := by
    rw [show -(1/Y)=(-1)*Y⁻¹ by ring,mul_pow,inv_pow,pow_sub₀ Y hy.ne' hk,
      show (-1:ℚ)^k = (-1:ℚ)^i*(-1)^(k-i) by rw [← pow_add,Nat.add_sub_of_le hk]]
    ring
  linear_combination Ring.choose a i * Ring.choose b (k-i) * hz

/-- A finite weighted estimate with a saving in the factor involving Y. -/
theorem estimate {Y W : ℚ} {A D m k : ℕ} (he : A = m+k+D)
    (hy : 1 ≤ Y) (hw : 0 ≤ W) (hr : (A:ℚ) ≤ Y*D) :
    |(F (-half D) (half A) k).eval ((Y-1)/4)| * W^k * (1+W)^m ≤
      Y^k * (1+(1-1/Y)*W)^(A+1) := by
  have hY : 0 < Y := by linarith
  have hc : half A + -half D = ((m+k:ℕ):ℚ) := by
    unfold half
    rw [he]
    push_cast
    ring
  have hx : 0 ≤ 1/Y := by positivity
  have hx' : 1/Y ≤ 1 := (div_le_iff₀ hY).mpr (by linarith)
  have ha : half A * (1/Y) + -half D ≤ 0 := by
    unfold half
    field_simp
    linarith
  have hq := nonneg hc hx ha k (by omega)
  have h := congrArg abs (reverse (half A) (-half D) Y k hY)
  rw [abs_of_nonneg (mul_nonneg (by positivity) hq),abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul] at h
  have hu := upper hc hx hx' hw ha (by omega) (show k ≤ m+k by omega)
  rw [Nat.add_sub_cancel] at hu
  rw [← h,mul_assoc,mul_assoc,← mul_assoc (q _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Erdos699.Peaks.Eight.AP.BinomialQ
