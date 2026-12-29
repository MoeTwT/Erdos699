module

public import Erdos699.EightGeoSignedQuadratic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Ring

/-!
# The last root on a line of deficit one

The leading coefficient is fixed on parallel lines. If the first three
sections split completely and the fourth lacks one root, its missing
first moment is integral and its missing second moment is its square.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
open Finset MvPolynomial Twelve Wide Line
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {μ : GridPt → ℕ} {F : Biv} {d : ℕ}

private def quad (P : Polynomial ℤ) (d : ℕ) :=
  (P.coeff (d-1))^2 - 2*P.coeff d*P.coeff (d-2)

private theorem full_coeff {P : Polynomial ℤ} {m : ℕ → ℕ}
    (hd : 2 ≤ d) (hs : ∑ t ∈ range 8, m t = d)
    (hp : P = Polynomial.C (P.coeff d) * factors (range 8) m) :
    P.coeff (d-1) = -P.coeff d * (Wide.first (range 8) m : ℤ) ∧
    quad P d = (P.coeff d)^2 * (Wide.second (range 8) m : ℤ) := by
  obtain ⟨h1,h2⟩ := factors_coefficients _ _ hd hs
  have h1' : (factors (range 8) m).coeff (d-1) = -(Wide.first (range 8) m : ℤ) := by
    simpa only [Wide.first,Nat.cast_sum,Nat.cast_mul] using h1
  have h2' : (Wide.second (range 8) m : ℤ) =
      (Wide.first (range 8) m : ℤ)^2 - 2*(factors (range 8) m).coeff (d-2) := by
    simp only [Wide.first,Wide.second,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    omega
  have h₁ := congrArg (fun Q : Polynomial ℤ => Q.coeff (d-1)) hp
  have h₂ := congrArg (fun Q : Polynomial ℤ => Q.coeff (d-2)) hp
  simp only [Polynomial.coeff_C_mul,h1'] at h₁ h₂
  unfold quad
  rw [h₁,h₂,h2']
  constructor <;> ring

private theorem missing_coeff {P : Polynomial ℤ} {m : ℕ → ℕ}
    (hd : 3 ≤ d) (hs : ∑ t ∈ range 8, m t = d-1)
    (hp : P ≠ 0) (hle : P.natDegree ≤ d) (hv : factors (range 8) m ∣ P) :
    quad P d = (P.coeff d)^2 * (Wide.second (range 8) m : ℤ) +
      (P.coeff (d-1) + P.coeff d*(Wide.first (range 8) m : ℤ))^2 := by
  obtain ⟨Q,hq⟩ := hv
  have hf := (factors_degree (range 8) m).trans hs
  have hn : Q.natDegree ≤ 1 := by
    rw [hq] at hp hle
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),hf] at hle
    omega
  obtain ⟨a,b,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hn
  let V := factors (range 8) m
  have htop : V.coeff (d-1) = 1 := by
    rw [← hf]
    exact (factors_monic _ _).coeff_natDegree
  have hz : V.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by omega))
  obtain ⟨h1,h2⟩ := factors_coefficients _ _ (by omega : 2 ≤ d-1) hs
  have h1' : V.coeff (d-2) = -(Wide.first (range 8) m : ℤ) := by
    simpa only [Wide.first,Nat.cast_sum,Nat.cast_mul,Nat.sub_sub] using h1
  have h2' : (Wide.second (range 8) m : ℤ) = (Wide.first (range 8) m : ℤ)^2 - 2*V.coeff (d-3) := by
    simp only [Wide.first,Wide.second,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,V]
    rw [show d-1-2 = d-3 by omega] at h2
    omega
  have h (k : ℕ) (hk : 1 ≤ k) :
      P.coeff k = V.coeff (k-1)*a + V.coeff k*b := by
    rw [hq,mul_add,← mul_assoc,Polynomial.coeff_add,Polynomial.coeff_mul_C]
    have e : ((V * Polynomial.C a) * Polynomial.X).coeff k = V.coeff (k-1)*a := by
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk]
      rw [Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
    rw [show factors (range 8) m = V from rfl,e]
  unfold quad
  rw [h d (by omega),h (d-1) (by omega),h (d-2) (by omega),htop,hz,
    show d-1-1 = d-2 by omega,show d-2-1 = d-3 by omega,h1',h2']
  ring

def residual (μ : GridPt → ℕ) (side : Bool) : ℤ :=
  2*(moment μ side 2 : ℤ) - moment μ side 1 - moment μ side 3

def residualSq (μ : GridPt → ℕ) (side : Bool) : ℤ :=
  (sq μ side 0 : ℤ) - 3*sq μ side 1 + 3*sq μ side 2 - sq μ side 3

theorem residual_sq (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (side : Bool) (ha : ∀ i, i ≤ 2 → mass μ side i = d)
    (h3 : mass μ side 3 = d-1) : residualSq μ side = residual μ side ^ 2 := by
  let P (i : ℕ) := restrict 1 (slope side) (offset side i) F
  have hd2 : 2 ≤ d := by omega
  obtain ⟨A,B,C,D,E,G,h⟩ := parallel_coefficients 1 0 (by decide) (slope side) F d hd.le hd2
  have hA (i : ℕ) : (P i).coeff d = A := (h (offset side i)).1
  have hb (i : ℕ) : (P i).coeff (d-1) = B + offset side i*C := (h (offset side i)).2.1
  have hc (i : ℕ) : (P i).coeff (d-2) = D + offset side i*E + offset side i^2*G :=
    (h (offset side i)).2.2
  have hL : (P 3).coeff (d-1) = 2*(P 2).coeff (d-1) - (P 1).coeff (d-1) := by
    simp only [hb]
    cases side <;> simp [offset] <;> ring
  have hQ : quad (P 3) d = quad (P 0) d - 3*quad (P 1) d + 3*quad (P 2) d := by
    simp only [quad,hA,hb,hc]
    cases side <;> simp [offset] <;> ring
  have full (i : ℕ) (hi : i ≤ 2) : A ≠ 0 ∧
      (P i).coeff (d-1) = -A * (moment μ side i : ℤ) ∧
      quad (P i) d = A^2 * (sq μ side i : ℤ) := by
    obtain ⟨hn,hf'⟩ := saturated hf hd hd2 1 0 (by decide) _ _ _ (graph_coords _ _)
      _ _ (part_jets hm side i) (ha i hi)
    rw [← hA i]
    exact ⟨hn,full_coeff hd2 (ha i hi) hf'⟩
  have hm3 : quad (P 3) d = A^2 * (sq μ side 3 : ℤ) +
      ((P 3).coeff (d-1) + A*(moment μ side 3 : ℤ))^2 := by
    rw [← hA 3]
    exact missing_coeff hd3 h3 (Wide.restrict_ne_zero hf hd hd2 1 0 (by decide) _ _)
      ((degree_le 1 _ _ F).trans_eq hd)
      (factors_dvd 1 _ _ _ (graph_coords _ _) _ _ _ (part_jets hm side 3))
  obtain ⟨hn,_,hq0⟩ := full 0 (by decide)
  obtain ⟨_,hl1,hq1⟩ := full 1 (by decide)
  obtain ⟨_,hl2,hq2⟩ := full 2 (by decide)
  rw [hm3,hL,hl1,hl2,hq0,hq1,hq2] at hQ
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  unfold residualSq residual
  calc
    _ = (A^2 * (sq μ side 0 : ℤ) - 3*(A^2 * sq μ side 1) + 3*(A^2 * sq μ side 2)) -
        A^2 * sq μ side 3 := by ring
    _ = _ := by rw [← hQ]; ring

end Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
