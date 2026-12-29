module

public import Erdos699.EightCenteredGrid
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic.Ring

/-! # Exact translated coefficients in a triangular monic basis

The list contains the coefficients from the constant term up to the
penultimate term. The leading coefficient is always one. Translating
Horner's rule by t replaces a step by multiplication by X+t and addition
of the next coefficient. The two coordinate computations separate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Raised.Horner
open Finset MvPolynomial MonomialOrder

set_option Elab.async false
set_option maxHeartbeats 2000000

def poly (i : Fin 2) : List ℤ → Biv
  | [] => 1
  | c::cs => poly i cs * X i + C c

def step (t : ℤ) : ℤ → List ℤ → List ℤ
  | u, [] => [u]
  | u, x::xs => (u+t*x) :: step t x xs

def translated (t : ℤ) : List ℤ → List ℤ
  | [] => [1]
  | c::cs => step t c (translated t cs)

def atIndex : List ℤ → ℕ → ℤ
  | [], _ => 0
  | u::_, 0 => u
  | _::xs, k+1 => atIndex xs k

private theorem step_zero (t c : ℤ) (xs : List ℤ) :
    atIndex (step t c xs) 0 = c + t * atIndex xs 0 := by
  cases xs <;> simp [atIndex, step]

private theorem step_succ (t c : ℤ) (xs : List ℤ) (k : ℕ) :
    atIndex (step t c xs) (k+1) = atIndex xs k + t * atIndex xs (k+1) := by
  induction xs generalizing c k with
  | nil => simp [atIndex,step]
  | cons x xs ih =>
    cases k with
    | zero => simp only [step,atIndex,step_zero]
    | succ k => simpa only [step,atIndex] using ih x k

theorem at_bound {xs : List ℤ} {H : ℕ}
    (h : xs.all (fun u => decide (u.natAbs ≤ H)) = true) (k : ℕ) :
    (atIndex xs k).natAbs ≤ H := by
  induction xs generalizing k with
  | nil => simp [atIndex]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => exact h.1
    | succ k => exact ih h.2 k

private theorem add_const {P : Biv} (h : degLex.degree P ≠ 0) (z : ℤ) :
    degLex.degree (P + C z) = degLex.degree P := by
  apply degLex.degree_add_of_lt
  rw [degLex.degree_C, map_zero, degLex.toSyn_lt_iff_ne_zero, Ne, degLex.toSyn_eq_zero_iff]
  exact h

theorem degree (i : Fin 2) (cs : List ℤ) :
    degLex.degree (poly i cs) = Finsupp.single i cs.length ∧ poly i cs ≠ 0 := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    have he : degLex.degree (poly i cs * X i) = Finsupp.single i (cs.length + 1) := by
      rw [degLex.degree_mul ih.2 (X_ne_zero _),ih.1,degLex.degree_X,Finsupp.single_add]
    have hn : degLex.degree (poly i cs * X i) ≠ 0 := by rw [he];simp
    rw [poly,add_const hn,he,List.length_cons]
    refine ⟨rfl,degLex.ne_zero_of_degree_ne_zero ?_⟩
    rwa [add_const hn]

private theorem add_coeff (P Q : Biv) (d : Exp2) :
    (P + Q).coeff d = P.coeff d + Q.coeff d := by
  rw [AddMonoidAlgebra.coeff_add, add_apply]

private theorem mul_C_coeff (P : Biv) (v : ℤ) (d : Exp2) :
    (P * C v).coeff d = P.coeff d * v := by
  rw [mul_comm, coeff_C_mul, mul_comm]

private theorem off (p : Fin 2 → ℤ) {i r : Fin 2} (hi : i ≠ r)
    (cs : List ℤ) (d : Exp2) (hd : d r ≠ 0) :
    (shiftAt p (poly i cs)).coeff d = 0 := by
  have hx : shiftAt p (X i) = X i + C (p i) := aeval_X _ _
  have hc (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  induction cs generalizing d with
  | nil =>
    have hne : d ≠ 0 := fun h => hd (by rw [h]; rfl)
    rw [poly,map_one,coeff_one,ite_eq_right hne]
  | cons c cs ih =>
    have hne : d ≠ 0 := fun h => hd (by rw [h];rfl)
    rw [poly,map_add (shiftAt p),map_mul (shiftAt p),hx,hc,mul_add,add_coeff,add_coeff,coeff_mul_X',
      mul_C_coeff,ih d hd,coeff_C_of_ne_zero hne,zero_mul,add_zero,add_zero]
    split
    · apply ih
      simpa [Finsupp.tsub_apply,hi] using hd
    · rfl

private theorem slice (p : Fin 2 → ℤ) (i : Fin 2) (Q : Biv)
    (hq : ∀ d : Exp2, d i ≠ 0 → Q.coeff d = 0) (d : Exp2) (hd : d i = 0)
    (cs : List ℤ) (k : ℕ) :
    (Q * shiftAt p (poly i cs)).coeff (d + Finsupp.single i k) =
      Q.coeff d * atIndex (translated (p i) cs) k := by
  have hx : shiftAt p (X i) = X i + C (p i) := aeval_X _ _
  have hc (z : ℤ) : shiftAt p (C z) = C z := aeval_C _ _
  induction cs generalizing k with
  | nil =>
    rw [poly,map_one,mul_one,translated]
    cases k with
    | zero => simp [atIndex]
    | succ k => rw [hq _ (by simp [hd]),atIndex,atIndex,mul_zero]
  | cons c cs ih =>
    rw [poly,map_add (shiftAt p),map_mul (shiftAt p),hx,hc,mul_add,← mul_assoc,mul_add,
      add_coeff,add_coeff,mul_C_coeff,mul_C_coeff,ih,translated]
    cases k with
    | zero =>
      rw [Finsupp.single_zero,add_zero,coeff_mul_X',ite_eq_right (by
        simp [Finsupp.mem_support_iff,hd]),step_zero]
      ring
    | succ k =>
      rw [hq (d + Finsupp.single i (k+1)) (by simp [hd]),Finsupp.single_add,← add_assoc,coeff_mul_X,ih,step_succ]
      ring

theorem product_coeff (p : Fin 2 → ℤ) (xs ys : List ℤ) (d : Exp2) :
    (shiftAt p (poly 0 xs * poly 1 ys)).coeff d =
      atIndex (translated (p 0) xs) (d 0) * atIndex (translated (p 1) ys) (d 1) := by
  have h₀ := slice p 0 1 (fun e he => by
    rw [coeff_one,ite_eq_right (show e ≠ 0 from fun h => he (by rw [h];rfl))])
    0 rfl xs (d 0)
  simp only [one_mul,zero_add,coeff_one,ite_true] at h₀
  have h₁ := slice p 1 (shiftAt p (poly 0 xs)) (off p (by decide) xs)
    (Finsupp.single 0 (d 0)) (by simp) ys (d 1)
  have he : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  rw [he,h₀] at h₁
  rwa [map_mul]

end Erdos699.Peaks.Eight.Quint.Raised.Horner
