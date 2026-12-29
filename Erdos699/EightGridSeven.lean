module

public import Erdos699.EightGridSupport
public import Erdos699.EightOrders68

/-!
# Seven of the eight rows have a large common divisor

For any two different rows, one contains a grid gcd whose millionth
power exceeds n^11239. In particular either the origin or one of the two
points on the next row has a grid gcd above 2^1000000.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.GridSupport
open Finset Slots Nine Residual CyclicEight

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

private theorem distinct : ∀ w ∈ placements68, ¬ hasCollision w := by decide +kernel

private theorem unique_slot {n j p q : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p ∈ indices 8) (hq : q ∈ indices 8) (he : slot n p = slot n q) : p = q := by
  have hc := distinct _ (cover68 hij hj hbad le_rfl (by decide)).2
  rw [← slot_pack hij hj hbad] at hc
  simp only [hasCollision,Quad.pack] at hc
  rcases four_cases hp with rfl|rfl|rfl|rfl <;>
    rcases four_cases hq with rfl|rfl|rfl|rfl <;> omega

private theorem cap_failure {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ r : ℕ, r.Prime ∧ 8 ≤ r ∧ r ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (h : ¬ visible n j t) :
    ∃ p ∈ indices 8, slot n p = t ∧ 910080 < Fourteen.level 1000000 n p := by
  by_cases hp : ∃ p ∈ indices 8, slot n p = t
  · obtain ⟨p,hp,he⟩ := hp
    have hpos := (mem_filter.mp hp).2.pos
    refine ⟨p,hp,he,?_⟩
    by_contra! hlevel
    have hpow : (top n 14 p)^1000000 ≤ n^910080 :=
      (Nat.le_pow_clog (by omega : 1 < n) _).trans (Nat.pow_le_pow_right (by omega) hlevel)
    apply h (visible_of_cap hij hj hbad ht (pow_pos hpos _) hpow ?_)
    intro q hq heq
    obtain rfl := unique_slot hij hj hbad hp hq (he.trans heq.symm)
    apply pow_dvd_pow
    exact Finset.sup_le fun s hs => le_sup (f:=fun r => (n-r).factorization p)
      (range_mono (by decide : 8 ≤ 14) hs)
  apply False.elim
  apply h (visible_of_cap (P:=1) hij hj hbad ht (by decide)
    (by rw [one_pow]; exact Nat.one_le_pow _ _ (by omega)) ?_)
  exact fun p hi he => False.elim (hp ⟨p,hi,he⟩)

theorem visible_pair {n j t u : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hu : u < 8) (hne : t ≠ u) : visible n j t ∨ visible n j u := by
  by_contra! h
  obtain ⟨p,hp,he,hl⟩ := cap_failure hij hj hbad ht h.1
  obtain ⟨q,hq,hf,hr⟩ := cap_failure hij hj hbad hu h.2
  have hpq : p ≠ q := by rintro rfl; exact hne (he.symm.trans hf)
  exact (cap_pair (large hij hj hbad) (by omega) hp hq hpq).elim hl.not_ge hr.not_ge

theorem seven_visible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ S : Finset ℕ, S ⊆ range 8 ∧ 7 ≤ S.card ∧ ∀ t ∈ S, visible n j t := by
  classical
  let T := (range 8).filter fun t => ¬ visible n j t
  have h : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨hu,hm⟩ := mem_filter.mp hu
    by_contra hne
    exact (visible_pair hij hj hbad (mem_range.mp ht) (mem_range.mp hu) hne).elim hn hm
  refine ⟨range 8 \ T,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (show T ⊆ range 8 from filter_subset _ _),card_range]
    omega
  intro t ht
  exact of_not_not fun hh => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hh⟩)

theorem first_two {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    2^1000000 < Nat.gcd n j ∨ ∃ s : ℕ, s ≤ 1 ∧ 2^1000000 < Nat.gcd (n-1) (j-s) := by
  have hn := large hij hj hbad
  rcases visible_pair hij hj hbad (by decide : 0 < 8) (by decide : 1 < 8) (by decide) with h|h
  · obtain ⟨s,hs,hg⟩ := very_large (by decide) hn h
    obtain rfl : s = 0 := by omega
    exact Or.inl hg
  exact Or.inr (very_large (by decide) hn h)

end Erdos699.Peaks.Eight.GridSupport
