module

public import Erdos699.Eight025CubicForce
public import Erdos699.EightConicCount

/-!
# A quartic vanishing test

An integer divisible up to 420 by each complete row and divisible by
gcd(n,j) gains an extra factor from the origin. Pairwise overlaps of
different offsets divide 420. Bounding all ten overlaps still leaves
more than enough room in the degree-four comparison.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan Conic025

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1600000

private theorem big {a n g : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hu : n^166099 ≤ g^1000000) : a^240 < g := by
  by_contra! hs
  have hn0 := ha.trans_le ((Nat.le_self_pow (by decide : 100000000 ≠ 0) a).trans hn)
  have h := (Nat.pow_le_pow_left hn 3).trans ((Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 3 ≤ 166099)).trans (hu.trans (Nat.pow_le_pow_left hs 1000000)))
  rw [← pow_mul, ← pow_mul] at h
  exact (Nat.pow_lt_pow_right ha (by decide : 240*1000000 < 100000000*3)).not_ge h

theorem gcd_origin {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 2^240 < Nat.gcd n j :=
  big (by decide) (large hij hj hbad) (Conic025.gcd_power hij hj hbad hr)

private theorem paid {n j Z : ℕ} (hn : 8 ≤ n)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), n-t ∣ 420*Z) (hg : Nat.gcd n j ∣ Z) :
    Nat.gcd n j * ((n-6)*((n-7)*((n-3)*(n-4)))) ∣ 420^11 * Z := by
  have hd := Cubic025.four_rows (t:=3) (u:=4) (v:=6) (w:=7) hn
    (by decide) (dvd_refl (n-6)) (hrows 3 (by decide))
    (hrows 4 (by decide)) (hrows 7 (by decide)) (hrows 6 (by decide))
  have hm (t : ℕ) (ht : t < 8) (ht0 : t ≠ 0) : Nat.gcd (Nat.gcd n j) (n-t) ∣ 420 :=
    overlap hn (by decide : 0 < 8) ht ht0.symm (Nat.gcd_dvd_left _ _) (dvd_refl _)
  have h34 := (gcd_mul_dvd_mul_gcd (Nat.gcd n j) (n-3) (n-4)).trans
    (Nat.mul_dvd_mul (hm 3 (by decide) (by decide)) (hm 4 (by decide) (by decide)))
  have h7 := (gcd_mul_dvd_mul_gcd (Nat.gcd n j) (n-7) ((n-3)*(n-4))).trans
    (Nat.mul_dvd_mul (hm 7 (by decide) (by decide)) h34)
  have h6 := (gcd_mul_dvd_mul_gcd (Nat.gcd n j) (n-6) ((n-7)*((n-3)*(n-4)))).trans
    (Nat.mul_dvd_mul (hm 6 (by decide) (by decide)) h7)
  rw [show 420^11 * Z = (420*(420*(420*420)))*(420^6*(420*Z)) by ring]
  exact combine (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg _) _) hd h6

theorem zero {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (Z : ℕ) (hu : Z ≤ 2^80*n^4)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), n-t ∣ 420*Z) (hg : Nat.gcd n j ∣ Z) : Z = 0 := by
  by_contra! hne
  have hd := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420^11) (Nat.pos_of_ne_zero hne))
    (paid (by omega : 8 ≤ n) hrows hg)
  have h4 : n^4 ≤ 16*((n-6)*((n-7)*((n-3)*(n-4)))) := by
    rw [show n^4 = n*(n*(n*n)) by ring, show 16*((n-6)*((n-7)*((n-3)*(n-4)))) =
      2*(n-6)*(2*(n-7)*(2*(n-3)*(2*(n-4)))) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have he : Nat.gcd n j * n^4 ≤ (16*420^11*2^80)*n^4 := by
    calc
      _ ≤ Nat.gcd n j * (16*((n-6)*((n-7)*((n-3)*(n-4))))) := Nat.mul_le_mul_left _ h4
      _ = 16 * (Nat.gcd n j * ((n-6)*((n-7)*((n-3)*(n-4))))) := by ring
      _ ≤ 16 * (420^11 * Z) := Nat.mul_le_mul_left _ hd
      _ ≤ 16 * (420^11 * (2^80*n^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
      _ = _ := by ring
  have h := Nat.le_of_mul_le_mul_right he (pow_pos (by omega : 0 < n) _)
  exact (gcd_origin hij hj hbad hr).not_ge (h.trans (by decide +kernel))

end Erdos699.Peaks.Eight.Quartic025
