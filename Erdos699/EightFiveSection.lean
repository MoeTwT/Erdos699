module

public import Erdos699.EightSepticLocal
public import Erdos699.EightFiveVertical
public import Erdos699.EightQuintUnique
public import Erdos699.EightSoloPrimeStrongHeavy
import Mathlib.Data.Finset.Max

/-!
# The four free sections of the quintic split completely

A section with total order at most four has at least two marked
labels, so each order is at most three. The contact bound would
put its row product below the arithmetic lower bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open MvPolynomial Finset Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private theorem local_order {F : Biv} (hf : F ≠ 0) (p : Fin 2 → ℤ) :
    ∃ k : ℕ, (∃ d ∈ (shiftAt p F).support, d 0 + d 1 ≤ k) ∧
      ∀ d : Exp2, d 0 + d 1 < k → (shiftAt p F).coeff d = 0 := by
  have hne : shiftAt p F ≠ 0 := (map_ne_zero_iff _ (shiftAt p).injective).mpr hf
  obtain ⟨e,he,hmin⟩ := exists_min_image _ (fun d : Exp2 => d 0 + d 1)
    (support_nonempty.mpr hne)
  refine ⟨e 0 + e 1,⟨e,he,le_rfl⟩,fun d hd => notMem_support_iff.mp ?_⟩
  exact fun h => hd.not_ge (hmin d h)

private theorem positive_order {F : Biv} {p : Fin 2 → ℤ} {k : ℕ} (hz : eval p F = 0)
    (hm : ∃ d ∈ (shiftAt p F).support, d 0 + d 1 ≤ k) : 0 < k := by
  obtain ⟨d,hd,hle⟩ := hm
  by_contra! h
  have hd0 : d = 0 := by
    ext i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;>
      simp only [zero_apply] <;> omega
  apply mem_support_iff.mp hd
  rw [hd0,shiftAt_constant,hz]

private theorem small_order {S : Finset ℕ} {m : ℕ → ℕ}
    (hc : 2 ≤ S.card) (hm : ∀ s ∈ S, 0 < m s) (hs : ∑ s ∈ S, m s ≤ 4)
    {s : ℕ} (h : s ∈ S) : m s ≤ 3 := by
  have hh : 0 < (S.erase s).card := by rw [card_erase_of_mem h]; omega
  obtain ⟨u,hu⟩ := card_pos.mp hh
  have hpos := hm u (mem_of_mem_erase hu)
  have hle := single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) hu
  rw [← sum_erase_add _ m h] at hs
  omega

theorem free_section {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (sf : Small F) (hF : eval ![(n:ℤ),(j:ℤ)] F = 0) (hz : covers n j F)
    {t : ℕ} (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    F.coeff (expPair 0 5) ≠ 0 ∧ ∃ R : Roots, R.sorted t ∧
      R.count = (strongMarks n j t).card ∧
      (∀ y : ℤ, eval ![(t:ℤ),y] F = F.coeff (expPair 0 5) * R.val y) ∧
      ∀ s : ℕ, ∀ d : Exp2, d 0 + d 1 < R.labels.count s →
        (shiftAt ![(t:ℤ),(s:ℤ)] F).coeff d = 0 := by
  let S := strongMarks n j t
  have ht' : t < 8 := by simp at ht; omega
  have hc : 2 ≤ S.card := strong_two hij hj hbad hr ht
  have hst (s : ℕ) (hs : s ∈ S) := Quartic025.mark_le hij hj hbad ht' (mem_filter.mp hs).1
  choose m hm hv using fun s : ℕ => local_order ha.ne_zero ![(t:ℤ),(s:ℤ)]
  have hp (s : ℕ) (hs : s ∈ S) := positive_order (hz t ht' s hs) (hm s)
  have jet (s : ℕ) (_ : s ∈ S) := hv s
  refine sorted_vertical ha he hc hst hp jet (le_antisymm (vertical_order_le ha he _ _ _ jet) ?_)
  by_contra! h
  have hs : ∑ s ∈ S, m s ≤ 4 := Nat.le_of_lt_succ h
  have hb (s : ℕ) (hmem : s ∈ S) :
      (Nat.gcd (n-t) (j-s))^1000000 ≤ n^(242000*m s) := by
    have hms := small_order hc hp hs hmem
    have hpos := hp s hmem
    have hcases : ∃ r : ℕ, (m s = 1 ∧ r = 29) ∨ (m s = 2 ∧ r = 15) ∨
        (m s = 3 ∧ r = 10) := by
      rcases (show m s = 1 ∨ m s = 2 ∨ m s = 3 by omega) with h1|h2|h3
      · exact ⟨29,Or.inl ⟨h1,rfl⟩⟩
      · exact ⟨15,Or.inr (Or.inl ⟨h2,rfl⟩)⟩
      · exact ⟨10,Or.inr (Or.inr ⟨h3,rfl⟩)⟩
    obtain ⟨r,hr'⟩ := hcases
    exact (local_contact (large hij hj hbad) hij hj ht' (hst s hmem) ha sf he hF hr' (hm s)).le
  apply (strong_product_precise hij hj hbad hr ht).not_ge
  rw [← prod_pow]
  apply (prod_le_prod hb).trans
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right (by omega : 0 < n)
  omega

end Erdos699.Peaks.Eight.Quint
