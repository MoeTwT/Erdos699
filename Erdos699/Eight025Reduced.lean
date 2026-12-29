module

public import Erdos699.Eight025SeventeenCurve
public import Erdos699.EightLineCover

/-!
# Reducing to a finite question about sets of grid points

Keep every mark on a free row, but on the other rows keep only gcds
larger than the bound on the interpolating quartic. The definition of
a configuration below is independent of the row number n and index j.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open ShortSpan Finset

set_option Elab.async false
set_option maxHeartbeats 800000

def kept (n j t : ℕ) : Finset ℕ :=
  (marks n j t).filter fun s =>
    t ∈ ({3,4,6,7} : Finset ℕ) ∨ 2^145 < Nat.gcd (n-t) (j-s)

theorem kept_free {n j t : ℕ} (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    kept n j t = marks n j t := by
  ext s
  simp [kept, ht]

def Covered (S : ℕ → Finset ℕ) : Prop :=
  ∃ (m : ℕ) (L : List LineCover.Line), 0 < m ∧ L.length ≤ 5*m ∧
    (∀ l ∈ L, LineCover.valid l) ∧
    ∀ t : ℕ, t < 8 → ∀ s ∈ S t, m ≤ L.countP (LineCover.hit t s)

def ShortAxes (S : ℕ → Finset ℕ) : Prop :=
  ∀ a : ℕ, a < 8 →
    ((range 8).filter fun t => a ∈ S t).card ≤ 4 ∧
    ((range 8).filter fun t => ∃ s ∈ S t, s+a=t).card ≤ 4

structure Configuration (S : ℕ → Finset ℕ) : Prop where
  grid : ∀ t : ℕ, t < 8 → ∀ s ∈ S t, s ≤ t
  nonempty : ∀ t : ℕ, t < 8 → (S t).Nonempty
  sizes : ∀ t ∈ ({3,4,6,7} : Finset ℕ), 2 ≤ (S t).card ∧ (S t).card ≤ 4
  total : (S 3).card + (S 4).card + (S 6).card + (S 7).card = 13
  axes : ShortAxes S
  curve : ∃ P : Poly, P.k ≠ 0 ∧ ∀ t : ℕ, t < 8 → ∀ s ∈ S t, P.val t s = 0

theorem Poly.short_of_roots (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hk : P.k ≠ 0)
    (hb : ∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145)
    (hp : P.val n j = 0) {S : ℕ → Finset ℕ}
    (hz : ∀ t : ℕ, t < 8 → ∀ s ∈ S t, P.val t s = 0) : ShortAxes S := by
  have hb' (t : ℕ) (ht : t < 8) := hb t (by omega)
  intro a ha
  constructor
  · apply P.line_limit hij hj hbad hr hk hb' hp (c:=0) (d:=a) (by simp; omega)
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    simpa using hz t (mem_range.mp ht) _ hs
  apply P.line_limit hij hj hbad hr hk hb' hp (c:=1) (d:=-(a:ℤ)) (by simp; omega)
  intro t ht
  obtain ⟨ht,s,hs,he⟩ := mem_filter.mp ht
  rw [show 1 * (t:ℤ) + -(a:ℤ) = s by omega]
  exact hz t (mem_range.mp ht) _ hs

end Erdos699.Peaks.Eight.Quartic025
