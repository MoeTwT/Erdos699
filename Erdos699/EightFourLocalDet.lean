module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Prime valuations of determinants after integral changes of generators

The determinant estimate uses twice the valuation on each matrix entry.
Both index lists may contain gaps. Repeated labels give a zero determinant,
while any list of distinct labels has at least the weight of the initial list.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Finset Matrix
set_option maxHeartbeats 1200000

/-- Valuation lower bound with the zero rational included at every level. -/
def Bound (p : ℕ) (z : ℤ) (q : ℚ) : Prop := q = 0 ∨ z ≤ padicValRat p q

variable {p k : ℕ} {z : ℤ} {q r : ℚ}

theorem Bound.weaken {y : ℤ} (h : Bound p z q) (hy : y ≤ z) : Bound p y q :=
  h.imp_right (hy.trans ·)

variable [Fact p.Prime]

theorem Bound.add (hq : Bound p z q) (hr : Bound p z r) : Bound p z (q+r) := by
  by_cases hz : q+r = 0
  · exact Or.inl hz
  rcases hq with hq | hq
  · simpa [hq] using hr
  rcases hr with hr | hr
  · rw [hr, add_zero]
    exact Or.inr hq
  exact Or.inr ((le_min hq hr).trans (padicValRat.min_le_padicValRat_add hz))

theorem Bound.mul_int (a : ℤ) (h : Bound p z q) : Bound p z ((a:ℚ)*q) := by
  by_cases ha : (a:ℚ) = 0
  · exact Or.inl (by rw [ha, zero_mul])
  by_cases hq : q = 0
  · exact Or.inl (by rw [hq, mul_zero])
  right
  rw [padicValRat.mul ha hq, padicValRat.of_int]
  exact (h.resolve_left hq).trans (le_add_of_nonneg_left (Int.natCast_nonneg _))

theorem Bound.sum {ι : Type*} {f : ι → ℚ} {s : Finset ι}
    (h : ∀ i ∈ s, Bound p z (f i)) : Bound p z (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl sum_empty
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

private theorem val_prod {ι : Type*} (p : ℕ) [Fact p.Prime] {f : ι → ℚ} {s : Finset ι}
    (h : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hh : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, padicValRat.mul (h a (mem_insert_self ..))
      (prod_ne_zero_iff.mpr hh), ih hh]

theorem det_weight (M : Matrix (Fin k) (Fin k) ℚ) (u v : Fin k → ℤ)
    (h : ∀ i j, M i j ≠ 0 → u i + v j ≤ 2 * padicValRat p (M i j))
    (hz : 2*z ≤ ∑ i, u i + ∑ j, v j) : Bound p z M.det := by
  rw [det_apply']
  apply Bound.sum
  intro σ _
  apply Bound.mul_int
  by_cases hq : ∏ i, M (σ i) i = 0
  · exact Or.inl hq
  right
  have hn := prod_ne_zero_iff.mp hq
  have he := sum_le_sum (s:=univ) fun i hi => h (σ i) i (hn i hi)
  rw [sum_add_distrib, Equiv.sum_comp σ u, ← mul_sum, ← val_prod p hn] at he
  omega

private theorem sorted_le (e : Fin k ↪o ℕ) (i : Fin k) : i.val ≤ e i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj : j < k := by omega
    exact (Nat.succ_le_iff.mpr (lt_of_le_of_lt (ih hj)
      (e.strictMono (show (⟨j,hj⟩ : Fin k) < ⟨j+1,hi⟩ from Nat.lt_succ_self j))))

theorem initial_le {w : ℕ → ℤ} (hw : Monotone w) {a : Fin k → ℕ} (ha : Function.Injective a) :
    ∑ j ∈ range k, w j ≤ ∑ i, w (a i) := by
  let s := univ.image a
  have hs : s.card = k := by rw [show s = _ from rfl, card_image_of_injective _ ha, card_univ,
    Fintype.card_fin]
  let e := s.orderEmbOfFin hs
  have h₁ : ∑ i, w (a i) = ∑ j ∈ s, w j := (sum_image ha.injOn).symm
  have h₂ : ∑ i, w (e i) = ∑ j ∈ s, w j := by
    rw [← sum_image e.injective.injOn, show univ.image e = s from image_orderEmbOfFin_univ s hs]
  rw [h₁, ← h₂, ← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun i _ => hw (sorted_le e i)

theorem det_labels {w : ℕ → ℤ} (hw : Monotone w) (B : ℕ → ℕ → ℚ)
    (h : ∀ i j, B i j ≠ 0 → w i + w j ≤ 2 * padicValRat p (B i j))
    (a b : Fin k → ℕ) :
    Bound p (∑ j ∈ range k, w j) (Matrix.of fun i j => B (a i) (b j)).det := by
  by_cases ha : Function.Injective a
  · by_cases hb : Function.Injective b
    · refine det_weight _ (w ∘ a) (w ∘ b) (fun i j => h (a i) (b j)) ?_
      rw [two_mul]
      exact add_le_add (initial_le hw ha) (initial_le hw hb)
    · rw [Function.Injective] at hb
      push Not at hb
      obtain ⟨i,j,hij,hd⟩ := hb
      exact Or.inl (det_zero_of_column_eq hd (by intro r; simp [hij]))
  · rw [Function.Injective] at ha
    push Not at ha
    obtain ⟨i,j,hij,hd⟩ := ha
    exact Or.inl (det_zero_of_row_eq hd (by funext r; simp [hij]))

/-- Integer combinations of rows preserve a common bound for all labelled determinants. -/
theorem det_span (M : Matrix (Fin k) (Fin k) ℚ) (R : ℕ → Fin k → ℚ)
    (hr : ∀ i, M i ∈ Submodule.span ℤ (Set.range R))
    (h : ∀ a : Fin k → ℕ, Bound p z (Matrix.of fun i j => R (a i) j).det) :
    Bound p z M.det := by
  classical
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hr i)
  let D := (Matrix.detRowAlternating : (Fin k → ℚ) [⋀^Fin k]→ₗ[ℚ] ℚ).toMultilinearMap
  have hm : M = (fun i => ∑ j ∈ (c i).support, ((c i j : ℤ) : ℚ) • R j) := by
    funext i
    simpa only [Finsupp.sum, Int.cast_smul_eq_zsmul] using (hc i).symm
  change Bound p z (D M)
  rw [hm, MultilinearMap.map_sum_finset]
  refine Bound.sum fun a _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply, ← Int.cast_prod]
  exact Bound.mul_int _ (h a)

end Erdos699.Peaks.Eight.FourPoint.Local
