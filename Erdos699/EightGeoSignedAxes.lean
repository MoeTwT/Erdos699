module

public import Erdos699.EightGeoSignedCore
import Mathlib.Tactic.FinCases

/-!
# Restoring both coordinate factors to the signed equation

Multiplying by the axis factors in j and n − j restores the full row
order.  All factors are nonzero on the evaluation range.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2400000

private def axes (A : Biv) (axis : ℕ → ℕ) : Biv :=
  ∏ i ∈ range 8, (A - C (i:ℤ)) ^ axis i

private theorem axes_degree {A : Biv} (ha : A.totalDegree ≤ 1) (axis : ℕ → ℕ) :
    (axes A axis).totalDegree ≤ ∑ i ∈ range 8, axis i := by
  refine (totalDegree_finsetProd ..).trans (sum_le_sum (fun i _ => ?_))
  have hf : (A - C (i:ℤ)).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le ha (by rw [totalDegree_C]; decide))
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ hf).trans_eq (Nat.mul_one _))

private theorem axes_ne {A : Biv} (axis : ℕ → ℕ) {a : Fin 2 → ℤ} (ha : 8 ≤ eval a A) :
    eval a (axes A axis) ≠ 0 := by
  rw [axes, map_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [map_pow, map_sub, eval_C]
  apply pow_ne_zero
  rw [mem_range] at hi
  omega

private theorem axes_order {A : Biv} (axis : ℕ → ℕ) {a : Fin 2 → ℤ} {i : ℕ}
    (hi : i < 8) (ha : eval a A = (i:ℤ)) :
    shiftAt a (axes A axis) ∈ idealOfVars (Fin 2) ℤ ^ axis i := by
  have hh : shiftAt a (A-C (i:ℤ)) ∈ idealOfVars (Fin 2) ℤ := by
    rw [← pow_one (idealOfVars (Fin 2) ℤ), mem_pow_idealOfVars_iff']
    intro e he
    rw [JetCover.degree_two] at he
    have hz : e = 0 := by
      ext u
      fin_cases u
      · change e 0 = 0
        omega
      · change e 1 = 0
        omega
    rw [hz, shiftAt_constant, map_sub, eval_C, ha, sub_self]
  rw [axes, ← prod_erase_mul _ _ (mem_range.mpr hi), map_mul, map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hh _)

def FullAt (n j D : ℕ) (m : ℕ → ℕ) : Prop :=
  ∃ G : Biv, G.totalDegree ≤ D ∧ eval ![(n:ℤ),(j:ℤ)] G ≠ 0 ∧
    ∀ p : GridPt, p.1 < 8 → p.2 ≤ p.1 → ∀ e : Exp2, e 0 + e 1 < m p.1 →
      (shiftAt (center p) G).coeff e = 0

theorem restore_axes {n j D E : ℕ} {m axis : ℕ → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (h : WitnessAt n j D m axis)
    (hd : D + (∑ i ∈ range 8, axis i) + (∑ i ∈ range 8, axis i) ≤ E) :
    FullAt n j E m := by
  obtain ⟨G,hG,hv,ho⟩ := h
  refine ⟨G * axes (X 1) axis * axes (X 0 - X 1) axis, ?_, ?_, ?_⟩
  · refine (totalDegree_mul ..).trans ((Nat.add_le_add ?_ ?_).trans hd)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add hG (axes_degree (by simp) _))
    · exact axes_degree ((totalDegree_sub ..).trans (max_le (by simp) (by simp))) _
  · rw [map_mul,map_mul]
    refine mul_ne_zero (mul_ne_zero hv (axes_ne _ ?_)) (axes_ne _ ?_)
    · rw [eval_X]
      change 8 ≤ (j:ℤ)
      omega
    · rw [map_sub,eval_X,eval_X]
      change 8 ≤ (n:ℤ)-j
      omega
  intro p hp hs e he
  let I := idealOfVars (Fin 2) ℤ
  let k := m p.1 - (axis p.2 + axis (p.1-p.2))
  have hg : shiftAt (center p) G ∈ I^k := by
    rw [mem_pow_idealOfVars_iff']
    intro d hlt
    rw [JetCover.degree_two] at hlt
    exact ho p hp hs d hlt
  have hx := axes_order (A:=X 1) (a:=center p) (i:=p.2) axis (by omega)
    (by rw [eval_X];rfl)
  have hy := axes_order (A:=X 0-X 1) (a:=center p) (i:=p.1-p.2) axis (by omega)
    (by rw [map_sub,eval_X,eval_X,Nat.cast_sub hs];rfl)
  have hk : m p.1 ≤ k + axis p.2 + axis (p.1-p.2) := by unfold k; omega
  have hm : shiftAt (center p) (G * axes (X 1) axis * axes (X 0-X 1) axis) ∈ I ^ m p.1 := by
    apply Ideal.pow_le_pow_right hk
    rw [map_mul,map_mul,pow_add,pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hg hx) hy
  exact (mem_pow_idealOfVars_iff' _ _).mp hm e (by rw [JetCover.degree_two]; exact he)

end Erdos699.Peaks.Eight.Quint.Geo
