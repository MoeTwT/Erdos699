module

public import Erdos699.EightMultiContact
public import Erdos699.EightDoubleWeighted
import all Erdos699.EightMultiContact
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Contact of different orders at different points

The rows of the linear system are jets indexed by a dependent pair.
The global polynomial and each local multiplier may use different
coefficient budgets. This allows charging high coefficients only in
the block in which they occur.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2300000

theorem variable_contact_of_bits {F : Biv} (P : Finset GridPt) (S : Finset Exp2)
    {μ l k : GridPt → ℕ} {H h b : ℕ} {C : GridPt → ℕ}
    (hg : H ≤ h) (hc : ∀ p ∈ P, C p ≤ h)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hl : ∀ p ∈ P, l p + μ p ≤ k p)
    (hS : ∀ p ∈ P, ∀ d ∈ S, ∀ e, ((shiftAt (center p) (monomial d 1)).coeff e).natAbs ≤ 2^H)
    (hF : ∀ p ∈ P, ∀ e, ((shiftAt (center p) F).coeff e).natAbs ≤ 2^(C p))
    (hs : S.card + ∑ p ∈ P, (indices (l p)).card < 2^b)
    (hbits : (h+b) * (∑ p ∈ P, (indices (k p)).card) <
      S.card * (h-H) + ∑ p ∈ P, (indices (l p)).card * (h-C p)) :
    ∃ G : Biv, G ≠ 0 ∧ G.support ⊆ S ∧ (∀ d, (G.coeff d).natAbs ≤ 2^h) ∧
      ∀ p ∈ P, ∃ U : Biv, ∀ d : Exp2, d 0 + d 1 ≤ k p →
        (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0 := by
  let T := S.disjSum (P.sigma fun q => indices (l q))
  let cost : Blocks → ℕ := Sum.elim (fun _ => H) (fun e => C e.1)
  have hbound (i : Blocks) (hi : i ∈ T) : cost i ≤ h := by
    rcases i with i|⟨p,i⟩
    · exact hg
    · have hi' : p ∈ P ∧ i ∈ indices (l p) := by simpa [T] using hi
      exact hc p hi'.1
  have hcol (i : Blocks) (_hi : i ∈ T) (x : Σ _p : GridPt, Exp2)
      (hx : x ∈ P.sigma fun p => indices (k p)) : ((columnAt F x.1 i).coeff x.2).natAbs ≤ 2^(cost i) := by
    have hp := (mem_sigma.mp hx).1
    rcases i with i|⟨q,i⟩
    · exact hS _ hp i (by simpa [T] using _hi) _
    · rw [columnAt]
      split
      next h =>
        subst q
        rw [coeff_monomial_mul']
        split
        · rw [one_mul]; exact hF _ hp _
        · exact Nat.zero_le _
      next => exact Nat.zero_le _
  obtain ⟨a, ha, hb, hz⟩ := Decic.weighted_dependence T (P.sigma fun p => indices (k p))
    (r:=h) (b:=b) cost (by unfold T; rwa [card_disjSum,card_sigma]) hbound
    (by simpa only [T,card_sigma,sum_disjSum,sum_sigma,cost,Sum.elim_inl,Sum.elim_inr,
      sum_const,smul_eq_mul] using hbits)
    (fun i x => (columnAt F x.1 i).coeff x.2) hcol
  let G := multiplier S (fun d => a (.inl d))
  let U (p : GridPt) := multiplier (indices (l p)) (fun d => a (.inr ⟨p,d⟩))
  have he (p : GridPt) (hp : p ∈ P) (d : Exp2) (hd : d 0 + d 1 ≤ k p) :
      (shiftAt (center p) G + U p * shiftAt (center p) F).coeff d = 0 := by
    unfold G U
    rw [← local_sum hp, coeff_sum]
    simp only [coeff_C_mul]
    exact hz ⟨p,d⟩ (mem_sigma.mpr ⟨hp,mem_indices.mpr hd⟩)
  refine ⟨G, ?_, multiplier_support _ _, ?_, fun p hp => ⟨U p, he p hp⟩⟩
  · intro hzero
    obtain ⟨i,hi,hne⟩ := ha
    rcases i with i|⟨p,i⟩
    · have hi' : i ∈ S := by simpa [T] using hi
      have hgi : G.coeff i = 0 := by rw [hzero]; rfl
      unfold G at hgi
      rw [coeff_multiplier, ite_eq_left hi'] at hgi
      exact hne hgi
    · have hi' : p ∈ P ∧ i ∈ indices (l p) := by simpa [T] using hi
      have hu : i ∈ (U p).support := by
        apply mem_support_iff.mpr
        unfold U
        rw [coeff_multiplier, ite_eq_left hi'.2]
        exact hne
      obtain ⟨d,hd,hk⟩ := order_mul_le ⟨i,hu,mem_indices.mp hi'.2⟩ (hμ p hi'.1)
      have hprod := he p hi'.1 d (hk.trans (hl p hi'.1))
      rw [hzero, map_zero, zero_add] at hprod
      exact mem_support_iff.mp hd hprod
  · intro d
    unfold G
    rw [coeff_multiplier]
    split
    next hd => exact hb (.inl d) (by simpa [T] using hd)
    exact Nat.zero_le _

end Erdos699.Peaks.Eight.Quint
