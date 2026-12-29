module

public import Erdos699.EightDecicRoot
public import Erdos699.EightDoubleThree
public import Erdos699.EightDoubleEscape
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Residual equations on simple marks

The three independent decics share the prime curve through the candidate.
Dividing them by that curve leaves three independent polynomials which
vanish on all its simple marks. Two further coefficient conditions on
these quotients still leave a nonzero integral linear combination.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial Solo

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 8000000

def simple_points (n j : ℕ) (A : Biv) : Finset (ℕ × ℕ) :=
  (points n j).filter fun p =>
    ∃ e ∈ (shiftAt ![(p.1:ℤ),(p.2:ℤ)] A).support, e 0 + e 1 ≤ 1

theorem mem_simple_points {n j : ℕ} {A : Biv} {p : ℕ × ℕ} :
    p ∈ simple_points n j A ↔ p ∈ points n j ∧
      ∃ e ∈ (shiftAt ![(p.1:ℤ),(p.2:ℤ)] A).support, e 0 + e 1 ≤ 1 := mem_filter

private theorem residual_zero {n j : ℕ} {A B : Biv} (hz : jets n j 2 (A * B))
    (p : ℕ × ℕ) (hp : p ∈ simple_points n j A) : eval ![(p.1:ℤ),(p.2:ℤ)] B = 0 := by
  obtain ⟨hm, ho⟩ := mem_simple_points.mp hp
  obtain ⟨ht, hs⟩ := mem_points.mp hm
  by_contra he
  rw [← shiftAt_constant] at he
  obtain ⟨d, hd, hd'⟩ := order_mul_le ho
    ⟨0, mem_support_iff.mpr he, le_refl 0⟩
  have h := hz _ ht _ hs d (by omega)
  rw [map_mul] at h
  exact mem_support_iff.mp hd h

private theorem combine_three {A : Biv} {V B : Fin 3 → Biv} (hi : LinearIndependent ℤ V)
    (hv : ∀ i, V i = A * B i) (hb : ∀ i d, ((B i).coeff d).natAbs ≤ 2^4000)
    {T : Finset Exp2} (ht : T.card ≤ 2) :
    ∃ a : Fin 3 → ℤ, (∑ i, a i • B i) ≠ 0 ∧ ∀ d ∈ T, (∑ i, a i • B i).coeff d = 0 := by
  obtain ⟨a, ⟨i, _, hne⟩, _, hz⟩ := bounded_dependence (univ : Finset (Fin 3)) T
    (r := 10000) (H := 4000) (b := 2) (by decide)
    (by rw [card_univ, Fintype.card_fin]; omega)
    (fun i d => (B i).coeff d) (fun i _ d _ => hb i d)
  refine ⟨a, ?_, ?_⟩
  · intro h
    apply hne
    apply Fintype.linearIndependent_iff.mp hi a _ i
    simp_rw [hv, ← mul_smul_comm, ← Finset.mul_sum, h, mul_zero]
  intro d hd
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact hz d hd

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hcount : strongCount n j ≤ 21) {A : Biv} (ha : Prime A)
include hij hj hbad hcount ha

theorem residual_avoiding (da : A.totalDegree ≤ 10)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000) (hA : eval ![(n:ℤ),(j:ℤ)] A = 0)
    {T : Finset Exp2} (ht : T.card ≤ 2) :
    ∃ R : Biv, R ≠ 0 ∧ R.totalDegree ≤ 10 - A.totalDegree ∧
      (∀ d ∈ T, R.coeff d = 0) ∧ ∀ p ∈ simple_points n j A, eval ![(p.1:ℤ),(p.2:ℤ)] R = 0 := by
  obtain ⟨V, hv, hs⟩ := independent_three_of_avoiding
    (fun F => F ≠ 0 ∧ Decic F ∧ jets n j 2 F ∧ eval ![(n:ℤ),(j:ℤ)] F = 0) (by
      intro T ht
      obtain ⟨F, hf, sf, ho, hz, he⟩ := decic_avoiding hij hj hbad hcount ht
      exact ⟨F, hf, ⟨hf, sf, hz, he⟩, ho⟩)
  have hd (i) : A ∣ V i := by
    obtain ⟨_, sf, _, he⟩ := hs i
    exact wide_decic_dvd (large hij hj hbad) ha da ba (sf.1.trans (by decide))
      (fun d => (sf.2 d).trans (Nat.pow_le_pow_right (by decide) (by decide))) hA he
  choose B hB using hd
  have hb (i) := decic_factor_height (hs i).1 (hs i).2.1.1 (hs i).2.1.2
    (show B i ∣ V i by rw [hB i]; exact dvd_mul_left _ _)
  obtain ⟨a, hn, ho⟩ := combine_three hv hB hb ht
  refine ⟨∑ i, a i • B i, hn, ?_, ho, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    have hne := (hs i).1
    have hdeg := (hs i).2.1.1
    rw [hB i] at hne hdeg
    rw [totalDegree_mul_of_isDomain ha.ne_zero (right_ne_zero_of_mul hne)] at hdeg
    refine (totalDegree_smul_le ..).trans ?_
    omega
  · intro p hp
    rw [map_sum]
    apply sum_eq_zero
    intro i _
    have h := (hs i).2.2.1
    rw [hB i] at h
    rw [map_zsmul, residual_zero h p hp, smul_zero]

theorem ten_impossible (he : A.totalDegree = 10)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000) (hA : eval ![(n:ℤ),(j:ℤ)] A = 0) : False := by
  obtain ⟨R, hn, hd, ho, _⟩ := residual_avoiding hij hj hbad hcount ha he.le ba hA
    (T := {0}) (by simp)
  apply hn
  rw [he] at hd
  rw [totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree = 0 by omega),
    ho 0 (by simp), map_zero]

theorem nine_no_simple (he : A.totalDegree = 9)
    (ba : ∀ d, (A.coeff d).natAbs ≤ 2^4000) (hA : eval ![(n:ℤ),(j:ℤ)] A = 0) :
    simple_points n j A = ∅ := by
  obtain ⟨R, hn, hd, ho, hz⟩ := residual_avoiding hij hj hbad hcount ha
    (he.le.trans (by decide)) ba hA (T := {expPair 0 1, expPair 1 0}) card_le_two
  rw [he] at hd
  have hc : R.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold totalDegree
    apply Finset.sup_le
    intro d hd'
    rw [exp_sum]
    have hh := mem_indices.mp (support_le hd hd')
    by_contra! h
    have hm : d ∈ ({expPair 0 1, expPair 1 0} : Finset Exp2) := by
      rcases (show (d 0 = 0 ∧ d 1 = 1) ∨ (d 0 = 1 ∧ d 1 = 0) by omega) with h0 | h1
      · apply mem_insert.mpr; left
        ext i
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [h0]
      · apply mem_insert.mpr; right; apply mem_singleton.mpr
        ext i
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [h1]
    exact mem_support_iff.mp hd' (ho _ hm)
  apply eq_empty_of_forall_notMem
  intro p hp
  have h := hz p hp
  have hr := totalDegree_eq_zero_iff_eq_C.mp hc
  rw [hr, eval_C] at h
  exact hn (hr.trans (by rw [h, map_zero]))

end Erdos699.Peaks.Eight.Quint
