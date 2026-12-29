module

public import Erdos699.EightGeoSignedFacts
import all Erdos699.EightGeoSignedResidual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# First and second moments on two lines of deficit one

On every line which lacks precisely one root, the top three coefficients
determine the missing contributions to the first and second power sums.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
open Finset MvPolynomial Twelve Wide Line
set_option Elab.async false
set_option maxHeartbeats 2800000

variable {μ : GridPt → ℕ} {F : Biv} {d : ℕ}

theorem lifted (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) (hs : ∃ i, mass μ s i = d) :
    ∃ (A B K : ℤ) (q : ℕ → ℤ), A ≠ 0 ∧ q 0 - 3*q 1 + 3*q 2 - q 3 = 0 ∧
      ∀ i : ℕ, (mass μ s i = d →
        B + i*K = A * moment μ s i ∧ q i = A^2 * sq μ s i) ∧
        (mass μ s i = d-1 → q i = A^2 * sq μ s i + (B + i*K - A*moment μ s i)^2)
      := by
  let P (i : ℕ) := restrict 1 (slope s) (offset s i) F
  have hd2 : 2 ≤ d := by omega
  obtain ⟨A,B,C,D,E,G,h⟩ := parallel_coefficients 1 0 (by decide) (slope s) F d hd.le hd2
  have hA (i : ℕ) : (P i).coeff d = A := (h (offset s i)).1
  have hb (i : ℕ) : (P i).coeff (d-1) = B + offset s i*C := (h (offset s i)).2.1
  have hc (i : ℕ) : (P i).coeff (d-2) = D + offset s i*E + offset s i^2*G :=
    (h (offset s i)).2.2
  obtain ⟨j,hj⟩ := hs
  have hne := (saturated hf hd hd2 1 0 (by decide) _ _ _ (graph_coords _ _)
    _ _ (part_jets hm s j) hj).1
  let K := if s then C else -C
  have hK (i : ℕ) : (P i).coeff (d-1) = -(-B + i*K) := by
    rw [hb]
    cases s <;> simp [offset,K] <;> ring
  refine ⟨A,-B,K,fun i => quad (P i) d,(hA j) ▸ hne,?_,?_⟩
  · simp only [quad,hA,hb,hc]
    cases s <;> simp [offset] <;> ring
  · intro i
    constructor
    · intro hi
      obtain ⟨_,hp⟩ := saturated hf hd hd2 1 0 (by decide) _ _ _ (graph_coords _ _)
        _ _ (part_jets hm s i) hi
      have eq : (P i).coeff (d-1) = -(P i).coeff d * (moment μ s i : ℤ) ∧
          quad (P i) d = (P i).coeff d ^ 2 * sq μ s i :=
        full_coeff hd2 hi hp
      rw [hK, hA, neg_mul] at eq
      exact ⟨neg_injective eq.1,eq.2⟩
    · intro hi
      have eq : quad (P i) d = (P i).coeff d ^ 2 * sq μ s i +
          ((P i).coeff (d-1) + (P i).coeff d*(moment μ s i : ℤ))^2 :=
        missing_coeff hd3 hi (Wide.restrict_ne_zero hf hd hd2 1 0 (by decide) _ _)
          ((degree_le 1 _ _ F).trans_eq hd)
          (factors_dvd 1 _ _ _ (graph_coords _ _) _ _ _ (part_jets hm s i))
      change quad (P i) d = _
      rw [eq,hK,hA]
      ring

def r0 (μ : GridPt → ℕ) (s : Bool) : ℤ :=
  2*(moment μ s 1:ℤ) - moment μ s 2 - moment μ s 0

def r1 (μ : GridPt → ℕ) (s : Bool) : ℤ :=
  2*(moment μ s 2:ℤ) - moment μ s 3 - moment μ s 1

def r2 (μ : GridPt → ℕ) (s : Bool) : ℤ :=
  2*(moment μ s 1:ℤ) - moment μ s 0 - moment μ s 2

def r3 (μ : GridPt → ℕ) (s : Bool) : ℤ :=
  3*(moment μ s 1:ℤ) - 2*moment μ s 0 - moment μ s 3

variable (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool)
include hf hd hd3 hm

theorem missing_zero (a : mass μ s 0 = d-1) (b : mass μ s 1 = d)
    (c : mass μ s 2 = d) (e : mass μ s 3 = d) :
    -(residualSq μ s) = (r0 μ s)^2 := by
  obtain ⟨A,B,K,q,hn,he,h⟩ := lifted hf hd hd3 hm s ⟨1,b⟩
  obtain ⟨h1,hq1⟩ := (h 1).1 b
  obtain ⟨h2,hq2⟩ := (h 2).1 c
  rw [(h 0).2 a,hq1,hq2,((h 3).1 e).2] at he
  have hv : B + (↑(0:ℕ):ℤ)*K - A*moment μ s 0 = A*r0 μ s := by
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h1 h2 ⊢
    unfold r0
    linear_combination 2*h1 - h2
  rw [hv] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  unfold residualSq
  linear_combination -he

theorem missing_one (a : mass μ s 0 = d) (b : mass μ s 1 = d-1)
    (c : mass μ s 2 = d) (e : mass μ s 3 = d) :
    residualSq μ s = 3*(r1 μ s)^2 := by
  obtain ⟨A,B,K,q,hn,he,h⟩ := lifted hf hd hd3 hm s ⟨0,a⟩
  obtain ⟨h2,hq2⟩ := (h 2).1 c
  obtain ⟨h3,hq3⟩ := (h 3).1 e
  rw [((h 0).1 a).2,(h 1).2 b,hq2,hq3] at he
  have hv : B + (↑(1:ℕ):ℤ)*K - A*moment μ s 1 = A*r1 μ s := by
    simp only [Nat.cast_one,Nat.cast_ofNat] at h2 h3 ⊢
    unfold r1
    linear_combination 2*h2 - h3
  rw [hv] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  unfold residualSq
  linear_combination he

theorem missing_pair (a : mass μ s 0 = d) (b : mass μ s 1 = d)
    (c : mass μ s 2 = d-1) (e : mass μ s 3 = d-1) :
    residualSq μ s + 3*(r2 μ s)^2 = (r3 μ s)^2 := by
  obtain ⟨A,B,K,q,hn,he,h⟩ := lifted hf hd hd3 hm s ⟨0,a⟩
  obtain ⟨h0,hq0⟩ := (h 0).1 a
  obtain ⟨h1,hq1⟩ := (h 1).1 b
  rw [hq0,hq1,(h 2).2 c,(h 3).2 e] at he
  have hv : B + (↑(2:ℕ):ℤ)*K - A*moment μ s 2 = A*r2 μ s := by
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h0 h1 ⊢
    unfold r2
    linear_combination 2*h1 - h0
  have hw : B + (↑(3:ℕ):ℤ)*K - A*moment μ s 3 = A*r3 μ s := by
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h0 h1 ⊢
    unfold r3
    linear_combination 3*h1 - 2*h0
  rw [hv,hw] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  unfold residualSq
  linear_combination he

end Erdos699.Peaks.Eight.Quint.Geo.SignedMoment
