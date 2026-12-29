module

public import Erdos699.EightGenusPrice
public import Erdos699.EightGeoGenus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dual inequality with a support bound on an arbitrary finite set

The entries of the price vector may have either sign. A single parameter
t handles the support constraint, so no enumeration of subsets or ordering
of the coordinates is needed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
open Finset MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem finset_bound {α : Type*} (P : Finset α) (μ : α → ℕ) (a : α → ℤ)
    {g G N : ℕ} (hg : 0 < g) (t : ℕ)
    (hG : (∑ p ∈ P, μ p * (μ p-1)) ≤ G)
    (hN : (P.filter (fun p => 0 < μ p)).card ≤ N) :
    (∑ p ∈ P, floorCost g t (a p)) - (g:ℤ)*G - (t:ℤ)*N ≤
      ∑ p ∈ P, a p * μ p := by
  have h := sum_le_sum (s:=P) fun p _ => floor_le hg t (a p) (μ p)
  have he : (∑ p ∈ P, (g:ℤ) * ((μ p*(μ p-1):ℕ):ℤ)) ≤ (g:ℤ)*G := by
    rw [← mul_sum,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hG) (by omega)
  have hs : (∑ p ∈ P, if 0 < μ p then (t:ℤ) else 0) ≤ (t:ℤ)*N := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hN) (by omega)
  rw [sum_add_distrib,sum_add_distrib] at h
  omega

theorem price_bound {α : Type*} (P : Finset α) (μ : α → ℕ) (a : α → ℤ)
    {g G N : ℕ} (hg : 0 < g) (t : ℕ)
    (hG : (∑ p ∈ P, μ p * (μ p-1)) ≤ G)
    (hN : (P.filter (fun p => 0 < μ p)).card ≤ N) :
    (∑ p ∈ P, a p * μ p) ≤ (g:ℤ)*G + (t:ℤ)*N -
      ∑ p ∈ P, floorCost g t (-a p) := by
  have h := finset_bound P μ (fun p => -a p) hg t hG hN
  simp only [neg_mul,sum_neg_distrib] at h
  omega

theorem genus_energy {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {Q : GridPt}
    (hf : Prime F) (hd : 2 ≤ F.totalDegree) (hq : Q ∉ P)
    (hz : eval (center Q) F = 0)
    (hm : ∀ p ∈ P, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) :
    (∑ p ∈ P, μ p * (μ p-1)) ≤ (F.totalDegree-1)*(F.totalDegree-2) := by
  have h := genus_bound hf hd hq hz hm
  have he (x : ℕ) : x * (x-1) = 2 * (x * (x-1) / 2) := by
    cases x with
    | zero => rfl
    | succ x =>
      rw [Nat.succ_sub_one,Nat.mul_comm (x+1) x]
      exact (Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one x)).symm
  calc
    _ = ∑ p ∈ P, 2 * (μ p * (μ p-1) / 2) := sum_congr rfl fun p _ => he _
    _ ≤ _ := by rw [← mul_sum];omega

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
