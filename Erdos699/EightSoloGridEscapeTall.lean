module

public import Erdos699.EightSoloGridEscapeFree
public import Erdos699.EightSoloCurveLift
public import Erdos699.EightSoloCurveRows
public import Erdos699.Eight025ModularQuartic
import Mathlib.Data.Finset.Prod

/-!
# Recovering small quartics using all fifteen columns

An arbitrary nonzero quartic has a nonzero coefficient vector. Thus
at most fourteen of its grid zeros impose all the evaluation conditions.
This gives a short equation on the same set of points, with no condition
on the leading coefficient.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

private theorem evaluation (P : Poly) (x y : ℤ) :
    ∑ i, Box.mono x y i * P.vector i = P.val x y :=
  (sum_congr rfl fun _ _ => mul_comm _ _).trans (P.val_vector x y).symm

theorem shrink_all (S : Finset (ℕ × ℕ)) (hs : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (P : Poly) (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hz : ∀ p ∈ S, P.val p.1 p.2 = 0) :
    ∃ Q : Poly, (∃ X Y : ℤ, Q.val X Y ≠ 0) ∧ (∀ p ∈ S, Q.val p.1 p.2 = 0) ∧
      (∀ n j : ℕ, 8 ≤ n → j ≤ n → (Q.val n j).natAbs ≤ 2^145*n^4) ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (Q.val t s).natAbs ≤ 2^145) := by
  have hc : ∃ i ∈ (univ : Finset (Fin 15)), P.vector i ≠ 0 := by
    obtain ⟨X,Y,hxy⟩ := hne
    by_contra! h
    apply hxy
    rw [← evaluation P]
    exact sum_eq_zero fun i hi => by rw [h i hi,mul_zero]
  let W := fun p : ℕ × ℕ => Box.mono p.1 p.2
  obtain ⟨T,ht,hsize,hrows⟩ := Box.select_fewer S univ W P.vector hc
    (fun p hp => (evaluation P p.1 p.2).trans (hz p hp))
  have hc14 : T.card ≤ 14 := hsize.trans (by decide +kernel)
  obtain ⟨Q,hQ,hzQ,hb,hl⟩ := Box.fourteen_points hc14 (fun p hp => hs p (ht hp))
  refine ⟨Q,hQ,?_,hb,hl⟩
  intro p hp
  rw [← evaluation Q]
  exact hrows Q.vector (fun q hq => (evaluation Q q.1 q.2).trans (hzQ q hq)) p hp

theorem no_quartic_above (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hnc : ∀ P : Poly, ¬SmallCurve P n j) (P : Poly)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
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
  obtain ⟨Q,hQ,hzQ,hbQ,hlQ⟩ := shrink_all S hg P hne hz
  have h0 : Q.val n j = 0 := by
    apply Q.force_above hij hj hbad hB (hbQ n j (by omega) (by omega))
    intro t ht s hs h
    apply hzQ (t,s)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ht,mem_range.mpr (hs.trans_lt ht)⟩,
      hs,h⟩
  exact small_not_zero hij hj hbad hr hnc Q hQ hlQ h0

theorem no_tall_quartic (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hnc : ∀ P : Poly, ¬SmallCurve P n j) (P : Poly)
    (hne : ∃ X Y : ℤ, P.val X Y ≠ 0)
    (hl : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^199745) :
    P.val n j ≠ 0 :=
  no_quartic_above hij hj hbad hr hnc P hne (b:=199745) (by decide) hl

end Erdos699.Peaks.Eight.Solo
