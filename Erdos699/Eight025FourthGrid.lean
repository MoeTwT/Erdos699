module

public import Erdos699.Eight025SmallQuartic
public import Erdos699.Eight025QuarticForce
public import Erdos699.Eight025SeventeenShape
import Mathlib.Data.Int.ModEq

/-!
# Propagating the roots of an arbitrary quartic

The integer coefficients can depend on the unknown residue points.
The only input required for the height comparison is an estimate on
the value at the candidate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Poly
open ShortSpan Finset Conic025

set_option Elab.async false
set_option maxHeartbeats 1600000

theorem grid_dvd (P : Poly) {n j t s : ℕ} (ht : t ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-t) (j-s) : ℕ) : ℤ) ∣ P.val n j - P.val t s := by
  let g : ℤ := Nat.gcd (n-t) (j-s)
  have hx : (t : ℤ) ≡ n [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub ht]
    unfold g
    exact_mod_cast Nat.gcd_dvd_left (n-t) (j-s)
  have hy : (s : ℤ) ≡ j [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    unfold g
    exact_mod_cast Nat.gcd_dvd_right (n-t) (j-s)
  have h4 := (hy.pow 4).mul_left P.k
  have h3 := ((hx.mul_left P.p).add_right P.q).mul (hy.pow 3)
  have h2 := ((((hx.pow 2).mul_left P.r).add (hx.mul_left P.s)).add_right P.u).mul (hy.pow 2)
  have h1 := (((((hx.pow 3).mul_left P.v).add ((hx.pow 2).mul_left P.w)).add
    (hx.mul_left P.x)).add_right P.y).mul hy
  have h0 := (((((hx.pow 4).mul_left P.a).add ((hx.pow 3).mul_left P.b)).add
    ((hx.pow 2).mul_left P.c)).add (hx.mul_left P.d)).add_right P.e
  exact Int.modEq_iff_dvd.mp ((((h4.add h3).add h2).add h1).add h0)

theorem force (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hbound : (P.val n j).natAbs ≤ 2^80*n^4) (h0 : P.val 0 0 = 0)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s ∈ marks n j t, P.val t s = 0) :
    P.val n j = 0 := by
  have pay {t s : ℕ} (ht : t < 8) (hs : s ≤ t) (h : P.val t s = 0) :
      Nat.gcd (n-t) (j-s) ∣ (P.val n j).natAbs := by
    have hdiv := P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
    rw [h, sub_zero] at hdiv
    exact Int.natAbs_dvd_natAbs.mpr hdiv
  apply Int.natAbs_eq_zero.mp
  apply Quartic025.zero hij hj hbad hr _ hbound _ (pay (by decide : 0 < 8) (by decide : 0 ≤ 0) h0)
  intro t ht
  have ht' : t < 8 := by simp at ht; omega
  apply row_pay hij hj hbad ht' (free hr ht)
  intro p hp s hs he
  exact pay ht' hs (hrows t ht s (mem_image.mpr ⟨p,hp,he⟩))

end Erdos699.Peaks.Eight.Quartic025.Poly
