module

public import Erdos699.EightWideLine

/-!
# Three leading coefficients on parallel integer lines

Subtract the restriction at intercept zero lifted in the parameter
variable. The remaining factor of the graph equation lowers total degree.
Two such differences give the quadratic dependence of the third coefficient.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open MvPolynomial Line

set_option Elab.async false
set_option maxHeartbeats 1600000

private def lift (k : Fin 2) : Polynomial ℤ →+* Biv := Polynomial.eval₂RingHom C (X k)

private theorem restrict_lift (j k : Fin 2) (hjk : j ≠ k) (a b : ℤ)
    (P : Polynomial ℤ) : restrict j a b (lift k P) = P := by
  have h : (restrict j a b).comp (lift k) = RingHom.id (Polynomial ℤ) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [lift,restrict]
    · simp [lift,restrict,Line.coords,hjk.symm]
  exact DFunLike.congr_fun h P

private theorem lift_degree (k : Fin 2) (P : Polynomial ℤ) :
    (lift k P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  simp only [map_mul,map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have hc : lift k (Polynomial.C (P.coeff i)) = C (P.coeff i) := by simp [lift]
  have hx : lift k (Polynomial.X : Polynomial ℤ) = X k := by simp [lift]
  rw [hc,hx,totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private theorem difference (j k : Fin 2) (hjk : j ≠ k) (a : ℤ)
    (F : Biv) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 0 < d) :
    ∃ G : Biv, G.totalDegree < d ∧ ∀ b : ℤ,
      restrict j a b F = restrict j a 0 F + Polynomial.C b * restrict j a b G := by
  have hz : restrict j a 0 (F - lift k (restrict j a 0 F)) = 0 := by
    rw [map_sub,restrict_lift j k hjk,sub_self]
  obtain ⟨G,hG⟩ := equation_dvd j k hjk a 0 hz
  refine ⟨G,?_,?_⟩
  · by_cases hg : G = 0
    · simpa [hg] using hd0
    have h := (totalDegree_sub F (lift k (restrict j a 0 F))).trans
      (max_le hd ((lift_degree _ _).trans ((degree_le _ _ _ _).trans hd)))
    have hdeg := equation_degree j k hjk a 0
    have hne : equation j k a 0 ≠ 0 := by
      intro e
      simp [e] at hdeg
    rw [hG,totalDegree_mul_of_isDomain hne hg,hdeg] at h
    omega
  · intro b
    have hline : restrict j a b (equation j k a 0) = Polynomial.C b := by
      simp only [equation,restrict,map_sub,map_mul,eval₂Hom_C,eval₂Hom_X',
        Line.coords,ite_true,ite_false,hjk.symm,map_zero,add_zero,add_sub_cancel_left]
    have he := congrArg (restrict j a b) hG
    rw [map_sub,restrict_lift j k hjk,map_mul,hline] at he
    exact sub_eq_iff_eq_add'.mp he

theorem parallel_coefficients (j k : Fin 2) (hjk : j ≠ k) (a : ℤ)
    (F : Biv) (d : ℕ) (hd : F.totalDegree ≤ d) (hd0 : 2 ≤ d) :
    ∃ A B C D E G : ℤ, ∀ b : ℤ,
      (restrict j a b F).coeff d = A ∧
      (restrict j a b F).coeff (d-1) = B + b*C ∧
      (restrict j a b F).coeff (d-2) = D + b*E + b^2*G := by
  have top (P : Biv) (n : ℕ) (h : P.totalDegree ≤ n) (b : ℤ) :
      (restrict j a b P).coeff n = (restrict j a 0 P).coeff n := by
    by_cases hn : 0 < n
    · obtain ⟨H,hH,hE⟩ := difference j k hjk a P n h hn
      rw [hE b,Polynomial.coeff_add,Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_le j a b H).trans_lt hH),
        mul_zero,add_zero]
    · have hp := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
      conv_lhs => rw [hp]
      conv_rhs => rw [hp]
      simp [restrict]
  obtain ⟨P,hp,he⟩ := difference j k hjk a F d hd (by omega)
  obtain ⟨Q,hq,hf⟩ := difference j k hjk a P (d-1) (by omega) (by omega)
  refine ⟨_,(restrict j a 0 F).coeff (d-1),(restrict j a 0 P).coeff (d-1),
    (restrict j a 0 F).coeff (d-2),(restrict j a 0 P).coeff (d-2),
    (restrict j a 0 Q).coeff (d-2),fun b => ⟨top F d hd b,?_,?_⟩⟩
  · rw [he b,Polynomial.coeff_add,Polynomial.coeff_C_mul,top P (d-1) (by omega) b]
  rw [he b,Polynomial.coeff_add,Polynomial.coeff_C_mul,hf b,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,top Q (d-2) (by omega) b,mul_add,← mul_assoc,← pow_two,add_assoc]

end Erdos699.Peaks.Eight.Quint.Wide
