module

public import Erdos699.EightMultiContact
public import Erdos699.EightSigned
public import Erdos699.JetPlane
import Mathlib.Algebra.MvPolynomial.Funext
import all Erdos699.SevenTaylor

/-!
# Turning signed Taylor tables into equations in the grid coordinates

The table coordinates are j − 8 and n − 2j.  At the grid point (s+t,s)
the increments in those coordinates are Y and X − 2Y.  Both belong to
the origin ideal, so total orders in the table transfer to the grid.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Erdos699.Seven.Jet.Pack
open Erdos699.Seven
set_option Elab.async false
set_option maxHeartbeats 2000000

def WitnessAt (n j D : ℕ) (m axis : ℕ → ℕ) : Prop :=
  ∃ G : Biv, G.totalDegree ≤ D ∧ eval ![(n:ℤ),(j:ℤ)] G ≠ 0 ∧
    ∀ p : GridPt, p.1 < 8 → p.2 ≤ p.1 → ∀ e : Exp2,
      e 0 + e 1 < m p.1 - (axis p.2 + axis (p.1-p.2)) →
      (shiftAt (center p) G).coeff e = 0

private def fromTerms (L : List Jet.Term) : Biv :=
  (L.map fun w => C (w.c:ℤ) * ((X 1 - C 8)^w.i * (X 0 - X 1 - X 1)^w.j)).sum

private theorem fromTerms_degree {L : List Jet.Term} {D : ℕ} (h : Jet.degree L D) :
    (fromTerms L).totalDegree ≤ D := by
  have h₁ : (X 1 - C 8 : Biv).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_C]; decide))
  have h₂ : (X 0 - X 1 - X 1 : Biv).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_sub ..).trans
      (max_le (by simp) (by simp))) (by simp))
  induction L with
  | nil => simp [fromTerms]
  | cons w L ih =>
    rw [fromTerms, List.map_cons, List.sum_cons]
    apply (totalDegree_add ..).trans
    refine max_le ?_ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_mul ..).trans ((Nat.add_le_add ?_ ?_).trans (h w (by simp)))
    · exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left w.i h₁).trans_eq (Nat.mul_one _))
    · exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left w.j h₂).trans_eq (Nat.mul_one _))

private theorem fromTerms_eval (L : List Jet.Term) (x : Fin 2 → ℤ) :
    eval x (fromTerms L) = Jet.evaluate L (x 1 - 8) (x 0 - x 1 - x 1) := by
  induction L with
  | nil => simp [fromTerms, Jet.evaluate]
  | cons w L ih =>
    simp only [fromTerms, Jet.evaluate, List.map_cons, List.sum_cons, map_add, map_mul,
      eval_C, eval_X, map_pow, map_sub] at *
    rw [ih]

private theorem at_horner (L : Signed.Table) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    eval ![(n:ℤ),(j:ℤ)] (fromTerms (terms L)) = (horner L (j-8) (n-j-j):ℤ) := by
  rw [fromTerms_eval, horner_eval, Jet.cast_eval (by omega) (by omega)]
  change Jet.evaluate _ ((j:ℤ)-8) ((n:ℤ)-j-j) = _
  congr 1 <;> omega

private theorem translated (a x : Fin 2 → ℤ) (G : Biv) :
    eval x (shiftAt a G) = eval (fun i => x i + a i) G := by
  have hh : (eval x).comp (shiftAt a : Biv →+* Biv) = eval (fun i => x i+a i) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change eval x (aeval (fun i => X i + C (a i)) (C z)) = _
      simp
    · intro i
      change eval x (aeval (fun i => X i + C (a i)) (X i)) = _
      simp
  exact DFunLike.congr_fun hh G

private theorem table_expansion {L : List Jet.Term} {D : ℕ} (hd : Jet.degree L D) (s t : ℕ) :
    shiftAt (center (s+t,s)) (fromTerms L) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (D+1),
        C (Jet.jet L ((s:ℤ)-8) ((t:ℤ)-s) i j) * (X 1^i * (X 0-X 1-X 1)^j) := by
  apply MvPolynomial.funext
  intro x
  rw [translated, fromTerms_eval]
  change Jet.evaluate _ (x 1 + (s:ℤ)-8) (x 0 + ((s+t:ℕ):ℤ) - (x 1+s) - (x 1+s)) = _
  rw [show x 1 + (s:ℤ)-8 = x 1 + ((s:ℤ)-8) by ring,
      show x 0 + ((s+t:ℕ):ℤ) - (x 1+s) - (x 1+s) =
        x 0-x 1-x 1+((t:ℤ)-s) by push_cast;ring, Jet.expansion hd]
  simp only [map_sum, map_mul, eval_C, map_pow, eval_X, map_sub]

private theorem translated_order {L R : Signed.Table} {D s t r : ℕ}
    (hl : Jet.degree (terms L) D) (hr : Jet.degree (terms R) D)
    (ha : Signed.Agree L R s t r) :
    shiftAt (center (s+t,s)) (fromTerms (terms L) - fromTerms (terms R)) ∈
      idealOfVars (Fin 2) ℤ ^ r := by
  let I := idealOfVars (Fin 2) ℤ
  have hx (i : Fin 2) : X i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have hy : X 0 - X 1 - X 1 ∈ I := I.sub_mem (I.sub_mem (hx 0) (hx 1)) (hx 1)
  rw [map_sub, table_expansion hl, table_expansion hr, ← sum_sub_distrib]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine Ideal.sum_mem _ (fun j _ => ?_)
  rw [← sub_mul]
  rcases lt_or_ge (i+j) r with h | h
  · rw [ha _ _ h, sub_self, zero_mul]
    exact Ideal.zero_mem _
  apply Ideal.mul_mem_left
  apply Ideal.pow_le_pow_right h
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx 1) _) (Ideal.pow_mem_pow hy _)

theorem witness_of_signed {L R : Signed.Table} {n j D B : ℕ} {m axis : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hg : Signed.Good L R D B m axis)
    (hne : horner L (j-8) (n-j-j) ≠ horner R (j-8) (n-j-j)) :
    WitnessAt n j D m axis := by
  refine ⟨fromTerms (terms L) - fromTerms (terms R),
    (totalDegree_sub ..).trans (max_le (fromTerms_degree hg.1) (fromTerms_degree hg.2.1)), ?_, ?_⟩
  · rw [map_sub, at_horner L hij hj, at_horner R hij hj]
    exact sub_ne_zero.mpr (fun h => hne (Nat.cast_injective (R:=ℤ) h))
  · rintro ⟨a,b⟩ hp hba e he
    change a < 8 at hp
    change b ≤ a at hba
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hba
    have h := translated_order hg.1 hg.2.1 (hg.2.2.2 b t hp)
    apply (mem_pow_idealOfVars_iff' _ _).mp h
    rw [JetCover.degree_two]
    simpa only [Nat.add_sub_cancel_left] using he

end Erdos699.Peaks.Eight.Quint.Geo
