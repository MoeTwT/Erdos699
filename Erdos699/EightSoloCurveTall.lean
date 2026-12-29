module

public import Erdos699.EightSoloCurveShrink
public import Erdos699.EightSoloCurveLift
public import Erdos699.EightSoloCurveLine
import Mathlib.Data.Finset.Prod

/-!
# Nonvanishing at an enlarged height

First transfer a hypothetical equation to those points whose gcd exceeds
the original height. Shrink the equation on this finite set. The missing
gcds are small enough that the new quartic vanishes at the candidate,
whereupon it recovers every mark above 2^145.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1200000

variable {n j : ℕ}

theorem Poly.no_zero_above (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (hk : P.k = 0)
    {b : ℕ} (hB : b*36+145 ≤ 7191000)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^b) :
    P.val n j ≠ 0 := by
  intro hp
  let S := ((range 8) ×ˢ (range 8)).filter fun p =>
    p.2 ≤ p.1 ∧ 2^b < Nat.gcd (n-p.1) (j-p.2)
  have hg (p : ℕ × ℕ) (h : p ∈ S) : p.1 < 8 ∧ p.2 < 8 := by
    obtain ⟨ht,hs⟩ := mem_product.mp (mem_filter.mp h).1
    exact ⟨mem_range.mp ht,mem_range.mp hs⟩
  have hz (p : ℕ × ℕ) (h : p ∈ S) : P.val p.1 p.2 = 0 := by
    obtain ⟨ht,hs⟩ := hg p h
    obtain ⟨hs',hb⟩ := (mem_filter.mp h).2
    exact Conic025.root_of_large hp
      (P.grid_dvd (by omega : p.1 ≤ n) (by omega : p.2 ≤ j))
      ((hl p.1 ht p.2 hs').trans_lt hb)
  obtain ⟨Q,hkQ,hQ,hzQ,hbQ,hlQ⟩ := Box.shrink S hg P hne hk hz
  have h0 : Q.val n j = 0 := by
    apply Q.force_above hij hj hbad hB (hbQ n j (by omega) (by omega))
    intro t ht s hs h
    apply hzQ (t,s)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ht,mem_range.mpr (hs.trans_lt ht)⟩,
      hs,h⟩
  obtain ⟨t,ht,h4⟩ := hex
  exact (Nat.not_succ_le_self 3) (h4.trans (Q.three_large hij hj hbad hr ht hQ hkQ hlQ h0))

theorem Poly.no_tall_zero (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0) (hk : P.k = 0)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^50000) :
    P.val n j ≠ 0 :=
  P.no_zero_above hij hj hbad hr hex hne hk (b:=50000) (by decide) hl

end Erdos699.Peaks.Eight.Quartic025
