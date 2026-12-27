module

public import Erdos699.EightFourContact
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Four-pole moments and full row rank

Use the top coefficient of the remainder modulo the monic denominator.
This is the coefficient of X⁻¹ in the corresponding rational function
at infinity. It lets us work entirely with polynomials.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint
open Polynomial
variable {K : Type*} [Field K]
set_option maxHeartbeats 1400000

def moment (D N : K[X]) (i : ℕ) := ((X^i * N) %ₘ D).coeff (D.natDegree - 1)

def hankel (D N : K[X]) (k : ℕ) : Matrix (Fin k) (Fin (k+2)) K :=
  Matrix.of fun i j => moment D N (i.val + j.val)

theorem residual_contact {t c : Fin 4 → K} {m : Fin 4 → ℕ} {N : K[X]}
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i)) (Q : K[X]) (i : Fin 4) :
    (X - C (t i))^(m i) ∣ (Q*N) %ₘ (denominator t m) - C (c i) * Q := by
  have hd : (X - C (t i))^(m i) ∣ denominator t m :=
    Finset.dvd_prod_of_mem (fun a => (X - C (t a))^(m a)) (Finset.mem_univ i)
  rw [modByMonic_eq_sub_mul_div, sub_right_comm, mul_comm Q N, ← sub_mul]
  exact dvd_sub ((hn i).mul_right Q) (hd.mul_right _)

private theorem low_of_vanish {D R : K[X]} {k : ℕ} (hm : D.Monic)
    (hs : k + 3 ≤ D.natDegree) (hr : R.natDegree < D.natDegree)
    (hz : ∀ j < k+2, moment D R j = 0) : R.natDegree + k + 3 ≤ D.natDegree := by
  by_contra! h
  have hn : R ≠ 0 := by intro he; rw [he,natDegree_zero] at h; omega
  let j := D.natDegree - 1 - R.natDegree
  have hj : j < k+2 := by unfold j; omega
  have he : R.natDegree + j = D.natDegree - 1 := by unfold j; omega
  have hw : (X^j * R).degree < D.degree := by
    have hd : (X^j * R).natDegree < D.natDegree := by
      rw [natDegree_X_pow_mul _ hn]
      omega
    exact degree_lt_degree hd
  have ha := hz j hj
  rw [moment, (modByMonic_eq_self_iff hm).mpr hw, ← he, coeff_X_pow_mul] at ha
  exact leadingCoeff_ne_zero.mpr hn ha

private theorem transfer {D : K[X]} (hm : D.Monic) (T : K[X]) (j : ℕ) :
    moment D (T %ₘ D) j = moment D T j := by
  unfold moment
  apply congrArg (fun P : K[X] => P.coeff (D.natDegree - 1))
  symm
  apply modByMonic_eq_of_dvd_sub hm
  rw [← mul_sub, modByMonic_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private theorem coefficients [DecidableEq K] {k : ℕ} (hk : 0 < k) (v : Fin k → K) :
    ofFn k v = ∑ i : Fin k, v i • (X:K[X])^i.val := by
  rw [as_sum_range_C_mul_X_pow' _ (ofFn_natDegree_lt hk v), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [ofFn_coeff_eq_val_of_lt v i.isLt, smul_eq_C_mul]

private theorem row_sum [DecidableEq K] {k : ℕ} (hk : 0 < k) (D N : K[X]) (v : Fin k → K)
    (j : ℕ) : moment D (ofFn k v * N) j = ∑ i : Fin k, v i * moment D N (i.val + j) := by
  rw [coefficients hk v, moment, Finset.sum_mul, Finset.mul_sum, ← modByMonicHom_apply,
    map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← pow_add, Nat.add_comm j,
    map_smul, smul_eq_C_mul, coeff_C_mul]
  rfl

theorem independent [CharZero K] {t c : Fin 4 → K} {m : Fin 4 → ℕ} {k : ℕ} {N : K[X]}
    (ht : Function.Injective t) (hc : c 0 ≠ c 1) (hm : ∀ i, k < m i)
    (hn : ∀ i, (X - C (t i))^(m i) ∣ N - C (c i)) :
    LinearIndependent K (hankel (denominator t m) N k).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  let D := denominator t m
  have hd : D.Monic := monic_denominator t m
  have hsize : D.natDegree = ∑ i, m i := degree_denominator t m
  have hs : k + 3 ≤ D.natDegree := by
    rw [hsize, Fin.sum_univ_four]
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have h3 := hm 3
    omega
  have hd1 : D ≠ 1 := by intro h; rw [h, natDegree_one] at hs; omega
  let Q := ofFn k v
  have hvanish (j : ℕ) (hj : j < k+2) : moment D (Q*N %ₘ D) j = 0 := by
    rw [transfer hd, row_sum hk]
    have he := congrFun hv ⟨j,hj⟩
    rw [Finset.sum_apply] at he
    exact he
  have hlow := low_of_vanish hd hs (natDegree_modByMonic_lt (Q*N) hd hd1) hvanish
  rw [hsize] at hlow
  have hq := contact ht hc hm (ofFn_natDegree_lt hk v) hlow (residual_contact hn Q)
  have hv0 := injective_ofFn (R:=K) k (hq.trans (ofFn_zero k).symm)
  exact congrFun hv0 i

theorem minor {k : ℕ} {A : Matrix (Fin k) (Fin (k+2)) K}
    (ha : LinearIndependent K A.row) :
    ∃ e : Fin k ↪ Fin (k+2), (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨ι,e,he,hs,hi⟩ := exists_linearIndependent' K A.col
  let : Fintype ι := Fintype.ofInjective e he
  have hcard : Fintype.card (Fin k) = Fintype.card ι := by
    rw [← ha.rank_matrix, ← A.finrank_span_range_col, ← hs, finrank_span_eq_card hi]
  let b := Fintype.equivOfCardEq hcard
  refine ⟨⟨e ∘ b, he.comp b.injective⟩,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  exact hi.comp b b.injective

end Erdos699.Peaks.Eight.FourPoint
