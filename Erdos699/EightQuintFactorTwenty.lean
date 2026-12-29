module

public import Erdos699.EightQuintTwenty
import all Erdos699.EightQuintElim

/-!
# A prime quintic in the equality case

With twenty strong marks there is room for one equation. Its degree-five
prime divisor differs only by a nonzero integer factor, so it retains all
the roots and the coefficient bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial ShortSpan Solo

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j : ℕ}

/-- The prime equation itself is small and passes through all twenty marks
as well as the candidate. -/
theorem twenty_prime (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : strongCount n j = 20) :
    ∃ A : Biv, Prime A ∧ A.totalDegree = 5 ∧ Small A ∧
      (∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, eval ![(t:ℤ),(s:ℤ)] A = 0) ∧
      eval ![(n:ℤ),(j:ℤ)] A = 0 := by
  let S := ((range 8).sigma (strongMarks n j)).image fun p => (p.1,p.2)
  have hc : S.card ≤ 20 := by
    apply card_image_le.trans
    rw [card_sigma]
    exact he.le
  have hgrid (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨⟨t,s⟩,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hs⟩ := mem_sigma.mp hm
    have ht' := mem_range.mp ht
    exact ⟨ht',(Quartic025.mark_le hij hj hbad ht' (mem_filter.mp hs).1).trans_lt ht'⟩
  obtain ⟨F,hf,sf,hz⟩ := one_more S hc hgrid
  have hF (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s ∈ strongMarks n j t) :
      eval ![(t:ℤ),(s:ℤ)] F = 0 :=
    hz (t,s) (mem_image.mpr ⟨⟨t,s⟩,mem_sigma.mpr ⟨mem_range.mpr ht,hs⟩,rfl⟩)
  have h0 := forced_zero hij hj hbad sf hF
  obtain ⟨A,ha,hd,heq⟩ := factor_large hf sf h0 (no_four hij hj hbad hr)
  obtain ⟨c,hc',hfc⟩ := scalar_multiple hf sf hd heq
  have root (p : Fin 2 → ℤ) (hp : eval p F = 0) : eval p A = 0 := by
    rw [hfc,map_mul,eval_C] at hp
    exact (mul_eq_zero.mp hp).resolve_left hc'
  refine ⟨A,ha,heq,⟨heq.le,?_⟩,fun t ht s hs => root _ (hF t ht s hs),root _ h0⟩
  intro d
  have hb := sf.2 d
  rw [hfc,coeff_C_mul,Int.natAbs_mul] at hb
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc')).trans hb

theorem twenty_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : strongCount n j = 20) :
    ∃ F : Biv, F ≠ 0 ∧ Small F ∧
      (∀ t : ℕ, t < 8 → ∀ s ∈ strongMarks n j t, eval ![(t:ℤ),(s:ℤ)] F = 0) ∧
      eval ![(n:ℤ),(j:ℤ)] F = 0 ∧
      ∃ A : Biv, Prime A ∧ A ∣ F ∧ A.totalDegree = 5 := by
  obtain ⟨A,ha,heq,sa,hz,h0⟩ := twenty_prime hij hj hbad hr he
  exact ⟨A,ha.ne_zero,sa,hz,h0,A,ha,dvd_refl _,heq⟩

end Erdos699.Peaks.Eight.Quint
