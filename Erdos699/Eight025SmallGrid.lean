module

public import Erdos699.Eight025SmallCubic
import Mathlib.Data.Int.ModEq

/-!
# Moving a cubic equation to grid points with large common divisors

The argument uses a bound only on the small triangular grid. It is
independent of any separate estimates for individual coefficients.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025.SmallPoly

set_option Elab.async false
set_option maxHeartbeats 350000

theorem grid_dvd (P : SmallPoly) {n j t s : ℕ} (ht : t ≤ n) (hs : s ≤ j) :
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
  have h3 := (hy.pow 3).mul_left P.k
  have h2 := ((hx.mul_left P.p).add_right P.q).mul (hy.pow 2)
  have h1 := ((((hx.pow 2).mul_left P.r).add (hx.mul_left P.s)).add_right P.u).mul hy
  have h0 := ((((hx.pow 3).mul_left P.v).add ((hx.pow 2).mul_left P.w)).add
    (hx.mul_left P.x)).add_right P.y
  exact Int.modEq_iff_dvd.mp (((h3.add h2).add h1).add h0)

theorem grid_zero (P : SmallPoly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbound : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^150)
    (h0 : P.val n j = 0) {t s : ℕ} (ht : t < 8) (hs : s ≤ t)
    (hg : 2^150 < Nat.gcd (n-t) (j-s)) : P.val t s = 0 := by
  have hd := P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
  rw [h0,zero_sub] at hd
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_neg] at hd'
  by_contra hne
  exact ((hbound t ht s hs).trans_lt hg).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd')

end Erdos699.Peaks.Eight.Cubic025.SmallPoly
