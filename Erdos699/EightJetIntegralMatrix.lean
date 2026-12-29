module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Integral lifts of vectors in a modular kernel

Choose an invertible minor on the rows. Lift a rescaled target vector
entry by entry and cancel its image by Cramer's rule on the minor.
The resulting correction reduces to zero modulo the prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.JetLift
open Matrix Finset Module
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2000000000

variable {I J : Type} [Fintype I] [Fintype J]

private theorem minor {K : Type} [Field K] [DecidableEq I] {A : Matrix I J K}
    (h : Function.Surjective A.mulVec) :
    ∃ e : I ↪ J, (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨ι,e,he,hs,hi⟩ := exists_linearIndependent' K A.col
  let : Fintype ι := Fintype.ofInjective e he
  have hcard : Fintype.card I = Fintype.card ι := by
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card.mp h,
      ← A.finrank_span_range_col, ← hs, finrank_span_eq_card hi]
  let b := Fintype.equivOfCardEq hcard
  refine ⟨⟨e ∘ b, he.comp b.injective⟩,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  exact hi.comp b b.injective

private theorem small_det [DecidableEq I] (A : Matrix I I ℤ) (hk : Fintype.card I ≤ 5151)
    (hb : ∀ i j, (A i j).natAbs ≤ 2^333) :
    A.det.natAbs ≤ 2^1800000 := by
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, (2^333 : ℕ)^(Fintype.card I) := by
      apply sum_le_sum
      intro σ _
      have ht : (∏ i, A (σ i) i).natAbs ≤ (2^333 : ℕ)^Fintype.card I := by
        rw [Int.natAbs_prod]
        have hu : ∏ i, (A (σ i) i).natAbs ≤ ∏ _i : I, (2:ℕ)^333 :=
          prod_le_prod fun _ _ => hb _ _
        simpa only [prod_const,card_univ] using hu
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using ht
    _ = (Fintype.card I).factorial * (2^333)^(Fintype.card I) := by
      rw [sum_const,card_univ,Fintype.card_perm,smul_eq_mul]
    _ ≤ (2^13)^(Fintype.card I) * (2^333)^(Fintype.card I) := by
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans
        (Nat.pow_le_pow_left (hk.trans (by decide : 5151 ≤ 2^13)) _))
    _ ≤ 2^1800000 := by
      rw [← mul_pow,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

omit [Fintype I] in
private theorem image_height (A : Matrix I J ℤ) (hk : Fintype.card J ≤ 5151)
    (hb : ∀ i j, (A i j).natAbs ≤ 2^300) (v : J → ℤ) (hv : ∀ j, (v j).natAbs ≤ 2^20)
    (i : I) : ((A *ᵥ v) i).natAbs ≤ 2^333 := by
  change (∑ j, A i j * v j).natAbs ≤ _
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : J, (2^300 * 2^20 : ℕ) := by
      apply sum_le_sum
      intro j _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hb i j) (hv j)
    _ = Fintype.card J * (2^300 * 2^20) := by rw [sum_const,card_univ,smul_eq_mul]
    _ ≤ 2^333 := (Nat.mul_le_mul_right _ hk).trans (by decide)

private theorem add_bound {a b c : ℤ} (ha : a.natAbs ≤ 2^1800000)
    (hb : b.natAbs ≤ 2^20) (hc : c.natAbs ≤ 2^1800000) :
    (a*b-c).natAbs ≤ 2^2000000 := by
  rw [sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_neg,Int.natAbs_mul]
  refine (Nat.add_le_add (Nat.mul_le_mul ha hb) hc).trans ?_
  rw [← pow_add]
  have h : (2:ℕ)^1800000 ≤ 2^(1800000+20) := Nat.pow_le_pow_right (by decide) (by decide)
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem lift_kernel {p : ℕ} [Fact p.Prime] (hp : p ≤ 2^20)
    (A : Matrix I J ℤ) (hk : Fintype.card J ≤ 5151)
    (hb : ∀ i j, (A i j).natAbs ≤ 2^300)
    (hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec)
    (x : J → ZMod p) (hx : (A.map (Int.castRingHom (ZMod p))) *ᵥ x = 0) :
    ∃ y : J → ℤ, A *ᵥ y = 0 ∧ (∀ j, (y j : ZMod p) = x j) ∧
      ∀ j, (y j).natAbs ≤ 2^2000000 := by
  classical
  let φ := Int.castRingHom (ZMod p)
  obtain ⟨e,he⟩ := minor hs
  let N := A.submatrix id e
  have hN : (N.map φ).det ≠ 0 := he
  have hd : φ N.det ≠ 0 := by rw [RingHom.map_det]; exact hN
  let v : J → ℤ := fun j => ((φ N.det)⁻¹ * x j).val
  have hv : ∀ j, (v j).natAbs ≤ 2^20 := fun j => by
    simpa only [v,Int.natAbs_natCast] using (ZMod.val_lt ((φ N.det)⁻¹ * x j)).le.trans hp
  have heq : φ ∘ v = (φ N.det)⁻¹ • x := by
    funext j
    simp [φ,v]
  let b := A *ᵥ v
  let z := N.cramer b
  have hz : N *ᵥ z = N.det • b := Matrix.mulVec_cramer _ _
  have hmod : φ ∘ z = 0 := by
    have h0 : φ ∘ b = 0 := by
      funext i
      rw [Function.comp_apply,show b = A *ᵥ v from rfl,RingHom.map_mulVec,
        heq,Matrix.mulVec_smul]
      change ((φ N.det)⁻¹ • ((A.map (Int.castRingHom (ZMod p))) *ᵥ x)) i = _
      rw [hx,smul_zero]
    apply Matrix.mulVec_injective_of_det_ne_zero hN
    rw [Matrix.mulVec_zero]
    funext i
    rw [← RingHom.map_mulVec,hz,Pi.smul_apply,smul_eq_mul,map_mul]
    have hbi : φ (b i) = 0 := congrFun h0 i
    rw [hbi,mul_zero,Pi.zero_apply]
  have hI := (Fintype.card_le_of_embedding e).trans hk
  have hN' (i j) : (N i j).natAbs ≤ 2^333 :=
    (hb i (e j)).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hz' (i) : (z i).natAbs ≤ 2^1800000 := by
    rw [show z = N.cramer b from rfl,Matrix.cramer_apply]
    refine small_det _ hI fun j k => ?_
    rw [Matrix.updateCol_apply]
    split
    · exact image_height A hk hb v hv j
    exact hN' _ _
  let u : J → ℤ := Function.extend e z 0
  have hu (j) : φ (u j) = 0 ∧ (u j).natAbs ≤ 2^1800000 := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [show u (e i) = z i from e.injective.extend_apply _ _ _]
      exact ⟨congrFun hmod i,hz' i⟩
    rw [show u j = 0 from Function.extend_apply' _ _ _ h]
    simp
  refine ⟨N.det • v - u,?_,?_,?_⟩
  · rw [Matrix.mulVec_sub,Matrix.mulVec_smul,show u = Function.extend e z 0 from rfl,
      Matrix.mulVec_extend_zero e.injective,show A.submatrix id e = N from rfl,hz]
    exact sub_self _
  · intro j
    change φ (N.det * v j - u j) = x j
    rw [map_sub,map_mul,(hu j).1,sub_zero]
    have hvj : φ (v j) = (φ N.det)⁻¹ * x j := congrFun heq j
    rw [hvj,mul_inv_cancel_left₀ hd]
  intro j
  exact add_bound (small_det N hI hN') (hv j) (hu j).2

end Erdos699.Peaks.Eight.Quint.JetLift
