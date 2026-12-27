module

public import Erdos699.EightFourLocalDet
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-!
# Local estimates via weighted Taylor coefficients

A bound of weight z and slope e means that coefficient i has valuation
at least z − e i. In a truncated product we can divide out a factor
whose constant term has exactly its specified valuation.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Polynomial Finset
set_option maxHeartbeats 1400000

variable {p : ℕ} {x y z e : ℤ} {q r : ℚ} {A B : ℚ[X]}

def Weight (p : ℕ) (e z : ℤ) (A : ℚ[X]) : Prop :=
  ∀ i : ℕ, Bound p (z - e*i) (A.coeff i)

variable [Fact p.Prime]

theorem Bound.times (hq : Bound p x q) (hr : Bound p y r) : Bound p (x+y) (q*r) := by
  by_cases ha : q = 0
  · exact Or.inl (by rw [ha,zero_mul])
  by_cases hb : r = 0
  · exact Or.inl (by rw [hb,mul_zero])
  right
  rw [padicValRat.mul ha hb]
  exact add_le_add (hq.resolve_left ha) (hr.resolve_left hb)

theorem Bound.sub_same (hq : Bound p z q) (hr : Bound p z r) : Bound p z (q-r) := by
  have h := hr.mul_int (-1)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h
  rw [sub_eq_add_neg]
  exact hq.add h

theorem Bound.cancel_right (h : Bound p z (q*r)) (hr : r ≠ 0) (hv : padicValRat p r = y) :
    Bound p (z-y) q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  have h' := h.resolve_left (mul_ne_zero hq hr)
  rw [padicValRat.mul hq hr,hv] at h'
  exact Or.inr (by omega)

theorem Weight.mul (ha : Weight p e x A) (hb : Weight p e y B) :
    Weight p e (x+y) (A*B) := by
  intro i
  rw [coeff_mul]
  apply Bound.sum
  rintro ⟨j,k⟩ hj
  have hj : j + k = i := Finset.mem_antidiagonal.mp hj
  subst i
  rw [show x + y - e * ((j+k:ℕ):ℤ) = (x - e*j) + (y - e*k) by push_cast; ring]
  exact (ha j).times (hb k)

theorem Weight.pow (ha : Weight p e x A) (n : ℕ) :
    Weight p e (n*x) (A^n) := by
  induction n with
  | zero =>
    intro i
    cases i with
    | zero => right; simp
    | succ i => left; rw [pow_zero,coeff_one]; simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

theorem Weight.divide {N : ℕ} (hb : Weight p e y B) (hb0 : B.coeff 0 ≠ 0)
    (hv : padicValRat p (B.coeff 0) = y)
    (h : ∀ i < N, Bound p (z - e*i) ((A*B).coeff i)) :
    ∀ i < N, Bound p (z - y - e*i) (A.coeff i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hm := h i hi
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, Nat.sub_self] at hm
    have hs : Bound p (z - e*i) (∑ j ∈ range i, A.coeff j * B.coeff (i-j)) := by
      apply Bound.sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [show z - e*i = (z-y-e*j) + (y-e*((i-j:ℕ):ℤ)) by
        rw [Int.ofNat_sub hj'.le]; ring]
      exact (ih j hj' (hj'.trans hi)).times (hb (i-j))
    have hr := hm.sub_same hs
    rw [add_sub_cancel_left] at hr
    rw [show z-y-e*i = z-e*i-y by ring]
    exact hr.cancel_right hb0 hv

omit [Fact p.Prime] in
theorem Weight.taylor_linear {a b : ℚ} (hl : Bound p x (a-b)) (he : x ≤ e) :
    Weight p e x (taylor a (X - C b)) := by
  rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub]
  intro i
  rcases i with _|(_|i)
  · simpa using hl
  · right
    simpa using sub_nonpos.mpr he
  · left; simp [coeff_X]

theorem local_coefficient {a : ℚ} {N : ℕ} {Q R D : ℚ[X]}
    (hD : Weight p e y (taylor a D)) (hd : D.eval a ≠ 0)
    (hv : padicValRat p (D.eval a) = y)
    (hq : Weight p e z (taylor a Q)) (hr : (X-C a)^N ∣ R*D-Q)
    (hdeg : R.natDegree < N) :
    Bound p (z-y-e*((N-1:ℕ):ℤ)) (R.coeff (N-1)) := by
  have hw : X^N ∣ taylor a (R*D-Q) := by
    obtain ⟨U,hU⟩ := hr
    rw [hU,taylor_mul,taylor_pow,taylor_X_sub_C]
    exact dvd_mul_right _ _
  rw [map_sub,taylor_mul,X_pow_dvd_iff] at hw
  have hq' (i : ℕ) (hi : i < N) :
      Bound p (z-e*i) ((taylor a R * taylor a D).coeff i) := by
    have he := hw i hi
    rw [coeff_sub,sub_eq_zero] at he
    rw [he]
    exact hq i
  have hc := hD.divide (by rwa [taylor_coeff_zero]) (by rwa [taylor_coeff_zero]) hq'
    (N-1) (by omega)
  by_cases he : R.natDegree = N-1
  · rw [← he,coeff_taylor_natDegree] at hc
    rwa [← he]
  · left
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end Erdos699.Peaks.Eight.FourPoint.Local
