module

public import Erdos699.EightWideLineParallel
import Mathlib.Tactic.Ring

/-!
# Linear functionals on low-degree line restrictions

A functional uses the four highest coefficients and any finite set of
values. Multiplication by a linear factor gives a new functional on the
quotient, with the degree bound reduced by one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.CrossLines
open Polynomial Finset
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Samples := List (ℤ × ℤ)

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  pts : Samples

noncomputable section

def high (P : Polynomial ℤ) (n i : ℕ) : ℤ :=
  if i ≤ n then P.coeff (n-i) else 0

def read (P : Polynomial ℤ) (s : Samples) : ℤ :=
  (s.map fun q => q.2 * P.eval q.1).sum

def Form.act (f : Form) (d : ℕ) (P : Polynomial ℤ) : ℤ :=
  f.a * high P d 0 + f.b * high P d 1 + f.c * high P d 2 + f.e * high P d 3 +
    read P f.pts

end

def Form.lower (f : Form) (z : ℤ) : Form :=
  ⟨f.a-z*f.b,f.b-z*f.c,f.c-z*f.e,f.e,f.pts.map (fun q => (q.1,q.2*(q.1-z)))⟩

def Form.mono (f : Form) (n j : ℕ) : ℤ :=
  (if j = n then f.a else 0) + (if j+1 = n then f.b else 0) +
  (if j+2 = n then f.c else 0) + (if j+3 = n then f.e else 0) +
  (f.pts.map fun q => q.2 * q.1^j).sum

def Form.zero (f : Form) (n : ℕ) :=
  (List.range (n+1)).all fun i => decide (f.mono n i = 0)

theorem high_top (P : Polynomial ℤ) {n : ℕ} (h : P.natDegree ≤ n) (z : ℤ) :
    high ((X-C z)*P) (n+1) 0 = high P n 0 := by
  simp [high,sub_mul,coeff_X_mul,coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1 by omega)]

theorem high_next (P : Polynomial ℤ) (n i : ℕ) (z : ℤ) :
    high ((X-C z)*P) (n+1) (i+1) = high P n (i+1) - z * high P n i := by
  by_cases hi : i < n
  · have h : n+1-(i+1) = n-(i+1)+1 := by omega
    have h' : n-i = n-(i+1)+1 := by omega
    simp only [high,ite_eq_left (show i+1 ≤ n+1 by omega),ite_eq_left (show i+1 ≤ n by omega),
      ite_eq_left (show i ≤ n by omega),h,h',sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
  by_cases he : i = n
  · subst i
    simp [high,sub_mul]
  simp [high,show ¬i ≤ n by omega,show ¬i+1 ≤ n by omega]

theorem read_lower (P : Polynomial ℤ) (z : ℤ) (s : Samples) :
    read ((X-C z)*P) s = read P (s.map (fun q => (q.1,q.2*(q.1-z)))) := by
  simp [read,List.map_map,Function.comp_def,mul_assoc]

theorem lower_act (f : Form) (P : Polynomial ℤ) {n : ℕ} (h : P.natDegree ≤ n) (z : ℤ) :
    f.act (n+1) ((X-C z)*P) = (f.lower z).act n P := by
  simp only [Form.act,Form.lower,high_top P h,high_next P n 0,high_next P n 1,
    high_next P n 2,read_lower]
  ring

theorem read_mono (s : Samples) (u : ℤ) (j : ℕ) :
    read (C u * X^j) s = u * (s.map (fun q => q.2*q.1^j)).sum := by
  induction s with
  | nil => simp [read]
  | cons q s ih =>
    simp only [read,List.map_cons,List.sum_cons,eval_mul,eval_C,eval_pow,eval_X] at ih ⊢
    rw [ih]; ring

theorem high_mono (u : ℤ) (n j i : ℕ) :
    high (C u * X^j) n i = if j+i = n then u else 0 := by
  rw [high,coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

theorem act_mono (f : Form) (u : ℤ) (n j : ℕ) :
    f.act n (C u * X^j) = u * f.mono n j := by
  simp only [Form.act,Form.mono,high_mono,Nat.add_zero,read_mono]
  split_ifs <;> ring

theorem read_sum (s : Samples) (T : Finset ℕ) (f : ℕ → Polynomial ℤ) :
    read (∑ i ∈ T, f i) s = ∑ i ∈ T, read (f i) s := by
  induction s with
  | nil => simp [read]
  | cons q s ih =>
    simp only [read,List.map_cons,List.sum_cons] at ih ⊢
    rw [eval_finsetSum,Finset.mul_sum,ih,Finset.sum_add_distrib]

theorem zero_act {f : Form} {n : ℕ} (hz : f.zero n = true)
    (P : Polynomial ℤ) (hp : P.natDegree ≤ n) : f.act n P = 0 := by
  have hadd (T : Finset ℕ) (g : ℕ → Polynomial ℤ) :
      f.act n (∑ i ∈ T, g i) = ∑ i ∈ T, f.act n (g i) := by
    have hh (r : ℕ) : high (∑ i ∈ T, g i) n r = ∑ i ∈ T, high (g i) n r := by
      by_cases hr : r ≤ n <;> simp [high,hr]
    simp only [Form.act,hh,read_sum,Finset.mul_sum,Finset.sum_add_distrib]
  rw [P.as_sum_range_C_mul_X_pow,hadd]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ∈ List.range (n+1) := List.mem_range.mpr (by have := mem_range.mp hi; omega)
  have he : f.mono n i = 0 := of_decide_eq_true (List.all_eq_true.mp hz i hi')
  rw [act_mono,he,mul_zero]

end Erdos699.Peaks.Eight.Quint.Geo.CrossLines
