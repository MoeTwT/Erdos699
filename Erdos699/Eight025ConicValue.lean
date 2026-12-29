module

public import Erdos699.Eight025Conic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Congruences and height for the conic

At a grid point the common divisor of both displacements also divides
the change in the value of the conic. The height estimate is quadratic
in the coordinate bound, including when the coordinates are small.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025

set_option Elab.async false
set_option maxHeartbeats 3000000

theorem grid_dvd {n j r s t u v a b c d e : ℕ} (hr : r ≤ n) (hs : s ≤ j) :
    ((Nat.gcd (n-r) (j-s) : ℕ) : ℤ) ∣
      F t u v a b c d e n j - F t u v a b c d e r s := by
  let g : ℤ := Nat.gcd (n-r) (j-s)
  have hx : (r : ℤ) ≡ n [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hr]
    unfold g
    exact_mod_cast Nat.gcd_dvd_left (n-r) (j-s)
  have hy : (s : ℤ) ≡ j [ZMOD g] := by
    rw [Int.modEq_iff_dvd, ← Int.ofNat_sub hs]
    unfold g
    exact_mod_cast Nat.gcd_dvd_right (n-r) (j-s)
  have same (x : ℤ) : x ≡ x [ZMOD g] := Int.ModEq.refl _
  have hH : H t u a b c d r s ≡ H t u a b c d n j [ZMOD g] :=
    (((same _).mul (hy.sub (same _))).mul (hy.sub (same _))).add
      ((hx.sub (same _)).mul (((same _).mul hy).add (same _)))
  exact Int.modEq_iff_dvd.mp (((same _).mul hH).sub
    (((same _).mul (hx.sub (same _))).mul (hx.sub (same _))))

private theorem aux_bound {t u a b c d X Y N : ℕ} (ht : t ≤ 7) (hu : u ≤ 7)
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7) (hd : d ≤ 7)
    (hl : 7 ≤ N) (hx : X ≤ N) (hy : Y ≤ N) :
    (H t u a b c d X Y).natAbs ≤ 28*N^2 := by
  have h1 : ((u : ℤ)-t).natAbs ≤ 7 := by omega
  have h2 : ((Y : ℤ)-a).natAbs ≤ N := by omega
  have h3 : ((Y : ℤ)-b).natAbs ≤ N := by omega
  have h4 : ((X : ℤ)-t).natAbs ≤ N := by omega
  have h5 : ((a : ℤ)+b-c-d).natAbs ≤ 14 := by omega
  have h6 : ((c : ℤ)*d-a*b).natAbs ≤ 7*N := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    have := Nat.mul_le_mul hc hd
    have := Nat.mul_le_mul ha hb
    omega
  have h7 : (((a : ℤ)+b-c-d)*Y+(c*d-a*b)).natAbs ≤ 14*N+7*N := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul h5 hy) h6
  unfold H
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) (Nat.mul_le_mul h4 h7)).trans
  exact le_of_eq (by ring)

theorem value_bound {n j t u v a b c d e N : ℕ}
    (ht : t ≤ 7) (hu : u ≤ 7) (hv : v ≤ 7)
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7) (hd : d ≤ 7) (he : e ≤ 7)
    (hl : 7 ≤ N) (hn : n ≤ N) (hj : j ≤ N) :
    (F t u v a b c d e n j).natAbs ≤ 2^18*N^2 := by
  have h1 : ((v : ℤ)-t).natAbs ≤ 7 := by omega
  have h2 : ((v : ℤ)-u).natAbs ≤ 7 := by omega
  have h3 : ((n : ℤ)-t).natAbs ≤ N := by omega
  have h4 : ((n : ℤ)-u).natAbs ≤ N := by omega
  have h5 := aux_bound ht hu ha hb hc hd hl hn hj
  have h6 := aux_bound ht hu ha hb hc hd le_rfl hv he
  unfold F
  apply (Int.natAbs_sub_le _ _).trans
  simp only [Int.natAbs_mul]
  apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h5)
    (Nat.mul_le_mul (Nat.mul_le_mul h6 h3) h4)).trans
  rw [show 7*7*(28*N^2) + 28*7^2*N*N = 2744*N^2 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

end Erdos699.Peaks.Eight.Conic025
