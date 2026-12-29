module

public import Erdos699.EightContactLinear
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Simultaneous local contact with one curve

A common global polynomial is coupled to one independent multiplier at
each point.  The local multipliers cannot support a nontrivial relation
on their own, by the order of the translated curve at each point.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 1300000

abbrev GridPt := ℕ × ℕ
def center (p : GridPt) : Fin 2 → ℤ := ![(p.1 : ℤ),(p.2 : ℤ)]
private abbrev Blocks := Exp2 ⊕ (Σ _p : GridPt, Exp2)

private def columnAt (F : Biv) (p : GridPt) : Blocks → Biv
  | .inl e => shiftAt (center p) (monomial e 1)
  | .inr ⟨q,e⟩ => if q = p then monomial e 1 * shiftAt (center p) F else 0

private theorem local_sum {F : Biv} {P : Finset GridPt} {p : GridPt} (hp : p ∈ P)
    (S : Finset Exp2) (l : GridPt → ℕ) (a : Blocks → ℤ) :
    ∑ i ∈ S.disjSum (P.sigma fun q => indices (l q)), C (a i) * columnAt F p i =
      shiftAt (center p) (multiplier S (fun d => a (.inl d))) +
        multiplier (indices (l p)) (fun d => a (.inr ⟨p,d⟩)) * shiftAt (center p) F := by
  rw [sum_disjSum, sum_sigma, multiplier, multiplier, map_sum, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro d _
    have hc (z : ℤ) : shiftAt (center p) (C z) = C z := aeval_C _ _
    rw [columnAt, ← hc (a (.inl d)), ← map_mul, C_mul_monomial, mul_one]
  · rw [sum_eq_single_of_mem p hp]
    · simp only [columnAt, ite_true, ← mul_assoc, C_mul_monomial, mul_one]
    · intro q _ hq
      simp [columnAt,hq]

theorem multi_contact_of_bits {F : Biv} (P : Finset GridPt) (S : Finset Exp2)
    {μ l : GridPt → ℕ} {k H h b : ℕ}
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hl : ∀ p ∈ P, l p + μ p ≤ k)
    (hS : ∀ p ∈ P, ∀ d ∈ S, ∀ e, ((shiftAt (center p) (monomial d 1)).coeff e).natAbs ≤ 2^H)
    (hF : ∀ p ∈ P, ∀ e, ((shiftAt (center p) F).coeff e).natAbs ≤ 2^H)
    (hs : S.card + ∑ p ∈ P, (indices (l p)).card < 2^b)
    (hbits : (h + H + b) * (P.card * (indices k).card) <
      h * (S.card + ∑ p ∈ P, (indices (l p)).card)) :
    ∃ G : Biv, G ≠ 0 ∧ G.support ⊆ S ∧ (∀ d, (G.coeff d).natAbs ≤ 2^h) ∧
      ∀ p ∈ P, ∃ U : Biv, ∀ d : Exp2, d 0 + d 1 ≤ k →
        (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0 := by
  let T := S.disjSum (P.sigma fun q => indices (l q))
  have hcol (i : Blocks) (_hi : i ∈ T) (x : GridPt × Exp2)
      (hx : x ∈ P ×ˢ indices k) : ((columnAt F x.1 i).coeff x.2).natAbs ≤ 2^H := by
    have hp := (mem_product.mp hx).1
    rcases i with i|⟨q,i⟩
    · exact hS _ hp i (by simpa [T] using _hi) _
    · rw [columnAt]
      split
      · rw [coeff_monomial_mul']
        split
        · rw [one_mul]; exact hF _ hp _
        · exact Nat.zero_le _
      · exact Nat.zero_le _
  obtain ⟨a, ha, hb, hz⟩ := bounded_dependence T (P ×ˢ indices k)
    (r := h) (H := H) (b := b) (by unfold T; rwa [card_disjSum,card_sigma])
    (by unfold T; rwa [card_disjSum,card_sigma,card_product])
    (fun i x => (columnAt F x.1 i).coeff x.2) hcol
  let G := multiplier S (fun d => a (.inl d))
  let U (p : GridPt) := multiplier (indices (l p)) (fun d => a (.inr ⟨p,d⟩))
  have he (p : GridPt) (hp : p ∈ P) (d : Exp2) (hd : d 0 + d 1 ≤ k) :
      (shiftAt (center p) G + U p * shiftAt (center p) F).coeff d = 0 := by
    unfold G U
    rw [← local_sum hp, coeff_sum]
    simp only [coeff_C_mul]
    exact hz (p,d) (mem_product.mpr ⟨hp,mem_indices.mpr hd⟩)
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
