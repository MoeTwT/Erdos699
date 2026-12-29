module

public import Erdos699.Eight025SmallQuotient
public import Erdos699.Eight025SmallQuarticDivide
public import Erdos699.Eight025FourthGrid

/-!
# At most four intersections on each integer line missing the candidate

The conclusion uses the arithmetic nonvanishing of the cubic quotient.
A degree bound alone would allow a quartic containing an entire line.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Poly
open ShortSpan Cubic025 Finset

set_option Elab.async false
set_option maxHeartbeats 1300000

theorem line_limit (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hk : P.k ≠ 0)
    (hbound : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) {c d : ℤ} (hl : (j:ℤ) ≠ c*n+d)
    {S : Finset ℕ} (hS : ∀ t ∈ S, P.val t (c*t+d) = 0) : S.card ≤ 4 := by
  by_contra! h
  obtain ⟨Q,hkQ,heq⟩ := divide_of_five h hS
  have hne := SmallPoly.exists_ne_zero (Q:=Q) (by rw [hkQ]; exact hk)
  have hb := Q.quotient_bound c d (fun t ht s hs => by rw [← heq]; exact hbound t ht s hs)
  rw [heq] at hp
  exact no_small_cubic hij hj hbad hr Q hne (fun t ht s hs => hb t ht s (hs.trans_lt ht)) ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hl))

theorem axis_limit (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hk : P.k ≠ 0)
    (hbound : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) (hgrid : ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, P.val t s = 0)
    {a : ℕ} (ha : a < 8) :
    ((range 8).filter fun t => a ∈ marks n j t).card ≤ 4 ∧
    ((range 8).filter fun t => ∃ s ∈ marks n j t, s+a=t).card ≤ 4 := by
  constructor
  · apply P.line_limit hij hj hbad hr hk hbound hp (c:=0) (d:=a) (by simp; omega)
    intro t ht
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    simpa using hgrid t (mem_range.mp ht) a hm
  apply P.line_limit hij hj hbad hr hk hbound hp (c:=1) (d:=-(a:ℤ)) (by simp; omega)
  intro t ht
  obtain ⟨ht,s,hm,he⟩ := mem_filter.mp ht
  rw [show 1 * (t:ℤ) + -(a:ℤ) = s by omega]
  exact hgrid t (mem_range.mp ht) s hm

end Erdos699.Peaks.Eight.Quartic025.Poly
