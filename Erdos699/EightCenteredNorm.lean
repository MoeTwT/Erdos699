module

public import Erdos699.EightCenteredGrid
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Translation estimates for the centered basis -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Centered
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 5000

def bound (P : Biv) (H : ℕ) := ∀ d, (P.coeff d).natAbs ≤ H

variable {P Q : Biv} {H K : ℕ}

private theorem one_bound : bound 1 1 := by
  intro d
  rw [coeff_one]
  split <;> simp

private theorem bound.mono (h : bound P H) (hk : H ≤ K) : bound P K :=
  fun d => (h d).trans hk

private theorem bound.add (h : bound P H) (k : bound Q K) : bound (P+Q) (H+K) := by
  intro d
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h d) (k d))

private theorem bound.mulX (h : bound P H) (i : Fin 2) : bound (P * X i) H := by
  intro d
  rw [coeff_mul_X']
  split
  · exact h _
  exact Nat.zero_le _

private theorem bound.mulC (h : bound P H) (z : ℤ) : bound (P * C z) (H*z.natAbs) := by
  intro d
  rw [mul_comm,coeff_C_mul,Int.natAbs_mul,Nat.mul_comm H]
  exact Nat.mul_le_mul_left _ (h d)

private theorem bound.pow (h : bound P H) (Q : Biv) (m : ℕ)
    (hh : ∀ {R : Biv} {k : ℕ}, bound R k → bound (R*Q) (k*m)) (n : ℕ) :
    bound (P*Q^n) (H*m^n) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,← Nat.mul_assoc];exact hh ih

private def near (p : Fin 2 → ℤ) := ∀ i, 0 ≤ p i ∧ p i ≤ 7

private theorem quad_num (t : ℤ) (h : 0 ≤ t ∧ t ≤ 7) :
    1 + (2*t-7).natAbs + (t*t-7*t+3).natAbs ≤ 11 := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem quad_bound {p : Fin 2 → ℤ} (hp : near p) (h : bound P H) (i : Fin 2) :
    bound (P * shiftAt p (quad i)) (H*11) := by
  have hx : shiftAt p (X i) = X i + C (p i) := aeval_X _ _
  have hc (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  have he : shiftAt p (quad i) = X i * X i + X i * C (2*p i-7) +
      C (p i * p i - 7*p i + 3) := by
    rw [quad,map_add,map_mul,map_add,hx,hc,hc]
    simp only [map_add,map_mul,map_sub,map_neg,map_ofNat]
    ring
  rw [he,mul_add,mul_add,← mul_assoc,← mul_assoc]
  refine (((h.mulX i).mulX i).add ((h.mulX i).mulC _ )).add (h.mulC _) |>.mono ?_
  have hu := Nat.mul_le_mul_left H (quad_num (p i) (hp i))
  rwa [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hu

private theorem linear_bound {p : Fin 2 → ℤ} (hp : near p) (h : bound P H) (i : Fin 2) :
    bound (P * shiftAt p (linear i)) (H*5) := by
  have hx : shiftAt p (X i) = X i + C (p i) := aeval_X _ _
  have hc (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  rw [linear,map_add,hx,hc,add_assoc,← map_add,mul_add]
  refine ((h.mulX i).add (h.mulC _)).mono ?_
  have hk : (p i + -3).natAbs ≤ 4 := by have := hp i;omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left H hk) H).trans (by omega)

def cost (n : ℕ) := 11^(n/2)*5^(n%2)

private theorem term_bound {p : Fin 2 → ℤ} (hp : near p) (h : bound P H)
    (i : Fin 2) (n : ℕ) : bound (P * shiftAt p (term i n)) (H * cost n) := by
  rw [term,map_mul,map_pow,map_pow,← mul_assoc,cost,← Nat.mul_assoc]
  exact (h.pow _ 11 (fun h' => quad_bound hp h' i) _).pow _ 5
    (fun h' => linear_bound hp h' i) _

theorem basis_bound {p : Fin 2 → ℤ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 7) (d : Exp2) :
    bound (shiftAt p (basis d)) (cost (d 0) * cost (d 1)) := by
  have h := term_bound hp (term_bound hp one_bound 0 (d 0)) 1 (d 1)
  rw [one_mul,Nat.one_mul] at h
  rwa [basis,map_mul]

theorem basic_bound (d : Exp2) : bound (basis d) (cost (d 0) * cost (d 1)) := by
  have hs : (shiftAt (fun _ => 0)).toAlgHom = AlgHom.id ℤ Biv := by
    apply MvPolynomial.algHom_ext
    intro i
    have hx : shiftAt (fun _ => 0) (X i) = X i + C 0 := aeval_X _ _
    change shiftAt (fun _ => 0) (X i) = X i
    rw [hx, map_zero, add_zero]
  have hs' : shiftAt (fun _ => 0) (basis d) = basis d := DFunLike.congr_fun hs (basis d)
  have h := basis_bound (p:=fun _ => 0) (by intro i;decide) d
  rwa [hs'] at h

theorem combine_bound {k R : ℕ} {a : Exp2 → ℤ}
    (ha : ∀ i ∈ indices k, (a i).natAbs ≤ 2^R)
    (hb : ∀ i ∈ indices k, cost (i 0)*cost (i 1) ≤ 2^27)
    (hc : (indices k).card ≤ 2^8) : bound (combine (indices k) a) (2^(R+35)) := by
  intro d
  rw [combine,coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 2^R*2^27) (fun i hi => ?_)).trans ?_
  · rw [coeff_C_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _ hi) ((basic_bound _ _).trans (hb _ hi))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [← pow_add,← pow_add,show 8+(R+27)=R+35 by omega]

end Erdos699.Peaks.Eight.Quint.Centered
