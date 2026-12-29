module

public import Erdos699.Eight025Modular
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A finite modular left-inverse certificate

One witness per coefficient expresses its coordinate vector modulo p
as a combination of the given rows. Only a rectangular matrix product
and comparisons with the identity are checked. In particular no search
over coefficient vectors or modular divisions are needed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Modular025
open Finset

set_option Elab.async false
set_option maxHeartbeats 1500000

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
  {p : ℕ} {A : ρ → ι → ℤ} {B : ι → ρ → ℤ}

/-- The (j,i) entry of B A is the Kronecker delta modulo p. -/
def check (p : ℕ) (A : ρ → ι → ℤ) (B : ι → ρ → ℤ) : Bool :=
  decide (∀ j i,
    (p:ℤ) ∣ ((∑ r, A r i * B j r) - if i = j then 1 else 0))

theorem full_of_left_inverse
    (h : ∀ j i, (p:ℤ) ∣ ((∑ r, A r i * B j r) - if i = j then 1 else 0)) :
    Full p A := by
  intro x hx j
  have hd : (p:ℤ) ∣ ∑ r, (∑ i, x i * A r i) * B j r :=
    dvd_sum fun r _ => dvd_mul_of_dvd_left (hx r) _
  have he : (p:ℤ) ∣ ∑ i, x i * ((∑ r, A r i * B j r) - if i = j then 1 else 0) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_right (h j i) _
  simp only [mul_sub,sum_sub_distrib,mul_sum,← mul_assoc,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at he
  rw [sum_comm] at he
  simp only [sum_mul] at hd
  exact (dvd_sub_right hd).mp he

theorem full_of_check (h : check p A B = true) : Full p A := by
  apply full_of_left_inverse (B:=B)
  simpa only [check,decide_eq_true_eq] using h

/-- A smaller exact certificate can isolate one column even when the
remaining columns are dependent. Its weights require no normalization. -/
def isolates (A : ρ → ι → ℤ) (w : ρ → ℤ) (j : ι) : Bool :=
  decide (∀ i, (∑ r, A r i * w r) = 0 ↔ i ≠ j)

theorem zero_of_isolates {w : ρ → ℤ} {j : ι} (hc : isolates A w j = true)
    {x : ι → ℤ} (hx : ∀ r, ∑ i, x i * A r i = 0) : x j = 0 := by
  have h : ∀ i, (∑ r, A r i * w r) = 0 ↔ i ≠ j := by
    simpa only [isolates,decide_eq_true_eq] using hc
  have hs : ∑ i, x i * (∑ r, A r i * w r) = 0 := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    rw [← sum_mul,hx,zero_mul]
  rw [sum_eq_single j (fun i _ hi => by rw [(h i).2 hi,mul_zero]) (by simp)] at hs
  exact (mul_eq_zero.mp hs).resolve_right (fun he => (h j).1 he rfl)

end Erdos699.Peaks.Eight.Modular025
