module

public import Erdos699.SevenFourMatch
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Nonvanishing for two adjacent Padé forms

The determinant has degree at most m+k+2, and its coefficients below
that degree all vanish. Evaluation at −1/4 shows that the remaining
coefficient is nonzero. Consequently the two forms cannot both vanish
at the integer used in the comparison.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Seven.Four
open Polynomial

private theorem shift {u l : ℕ} (hu : 1 < u) (hl : l ≤ u) (a : ℚ) :
    X^l ∣ H u (a+1) - line * H u a := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, sub_eq_zero, mul_comm line, ← pow_one line, ← H_nat hu,
    coeff_H (hi.trans_le hl), coeff_H_mul (hi.trans_le hl), Nat.cast_one]

private def det (a b : ℚ) (m k : ℕ) :=
  F a b (m+1) * F b a (k+1) - line * F a b m * F b a k

private theorem det_degree (a b : ℚ) (m k : ℕ) :
    (det a b m k).natDegree ≤ m+k+2 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := F_degree a b (m+1)
    have := F_degree b a (k+1)
    omega
  · refine natDegree_mul_le.trans ?_
    have h₁ := F_degree b a k
    have h₂ := F_degree a b m
    have h₃ := Nat.le_trans natDegree_mul_le (Nat.add_le_add line_degree h₂)
    omega

set_option maxHeartbeats 1600000 in
private theorem det_order {m k : ℕ} {a b : ℚ} (he : a+b = ((m+k+1 : ℕ):ℚ)) :
    X^(m+k+2) ∣ det a b m k := by
  let u := m+k+2
  have hl : X^u ∣ F a b (m+1) - H u (a-k) * F b a k := by
    have h := match_order (u:=u) (m:=m+1) (k:=k) (a:=a) (b:=b)
      (by rw [he, show m+1+k=m+k+1 by omega]) (by unfold u; omega)
    rwa [show m+1+k+1 = u by unfold u; omega] at h
  have hr : X^u ∣ F a b m - H u (a-↑(k+1 : ℕ)) * F b a (k+1) := by
    exact match_order (m:=m) (k:=k+1) (a:=a) (b:=b) (u:=u) (by rw [he, show m+(k+1)=m+k+1 by omega]) (by unfold u; omega)
  have hs := shift (u:=u) (l:=u) (by unfold u; omega) le_rfl (a-↑(k+1 : ℕ))
  rw [show a-↑(k+1 : ℕ)+1=a-k by push_cast; ring] at hs
  have h := dvd_add
    (dvd_sub (dvd_mul_of_dvd_left hl (F b a (k+1)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr line) (F b a k)))
    (dvd_mul_of_dvd_left hs (F b a k * F b a (k+1)))
  convert h using 1
  unfold det
  ring

private theorem mono_nonzero {p : ℚ[X]} {l : ℕ} (ho : X^l ∣ p)
    (hd : p.natDegree ≤ l) (hz : p.eval (-1/4) ≠ 0) : p.eval 20 ≠ 0 := by
  obtain ⟨q,rfl⟩ := ho
  have hq : q ≠ 0 := by intro he; simp [he] at hz
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hq, natDegree_X_pow] at hd
  have hc := eq_C_of_natDegree_le_zero (by omega : q.natDegree ≤ 0)
  rw [eval_mul, eval_pow, eval_X, hc, eval_C] at hz ⊢
  exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hz)

theorem adjacent {A B m k : ℕ} (he : A+B+1 = m+(k+1)) (hk : k+1 ≤ A) :
    P A B (m+1) * Q A B (k+1) ≠ P A B m * Q A B k := by
  have hz : (det (half A) (half B) m k).eval (-1/4) ≠ 0 := by
    rw [det, eval_sub, eval_mul, eval_mul, eval_mul, F_root, F_root,
      show line.eval (-1/4) = 0 by norm_num [line], zero_mul, zero_mul, sub_zero]
    exact mul_ne_zero (half_ne _ _) (half_ne _ _)
  have hn := mono_nonzero (det_order (by rw [half_sum, he]; push_cast; ring))
    (det_degree _ _ _ _) hz
  rw [det, eval_sub, eval_mul, eval_mul, eval_mul, P_eval (A:=A) (B:=B) (m:=m+1) (by omega),
    P_eval (A:=A) (B:=B) (m:=m) (by omega),
    show line.eval 20 = 81 by norm_num [line]] at hn
  intro ht
  rw [← Q_eval hk, ← Q_eval (by omega : k ≤ A),
    show 2*A+1-2*k=2*A+1-2*(k+1)+2 by omega, pow_add, show (9:ℚ)^2 = 81 by norm_num] at ht
  apply hn
  apply mul_left_cancel₀ (show (9:ℚ)^(2*A+1-2*(k+1)) ≠ 0 by positivity)
  linear_combination ht

theorem nonzero_pair {A B m k : ℕ} (he : A+B+1 = m+(k+1)) (hk : k+1 ≤ A) (t : ℚ) :
    Q A B (k+1) - t*P A B m ≠ 0 ∨ Q A B k - t*P A B (m+1) ≠ 0 := by
  by_contra! ha
  apply adjacent he hk
  rw [sub_eq_zero.mp ha.1, sub_eq_zero.mp ha.2]
  ring

end Erdos699.Seven.Four
