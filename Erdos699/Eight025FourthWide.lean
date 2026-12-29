module

public import Erdos699.Eight025FourthGrid
import all Erdos699.Eight025QuarticForce
import Mathlib.Tactic.Ring

/-!
# A larger height allowance for quartic interpolation

The exponent 300 at the origin absorbs the cost of the ten pairwise
overlaps, the common multiplier 420, and the height factor 2^145.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan Conic025

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

private theorem big300 {a n g : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hu : n^166099 ≤ g^1000000) : a^300 < g := by
  by_contra! hs
  have hn0 := ha.trans_le ((Nat.le_self_pow (by decide : 100000000 ≠ 0) a).trans hn)
  have h := (Nat.pow_le_pow_left hn 4).trans ((Nat.pow_le_pow_right (by omega : 0 < n)
    (by decide : 4 ≤ 166099)).trans (hu.trans (Nat.pow_le_pow_left hs 1000000)))
  rw [← pow_mul, ← pow_mul] at h
  exact (Nat.pow_lt_pow_right ha (by decide : 300*1000000 < 100000000*4)).not_ge h

theorem gcd_origin300 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 2^300 < Nat.gcd n j :=
  big300 (by decide) (large hij hj hbad) (Conic025.gcd_power hij hj hbad hr)

theorem zero145 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (Z : ℕ) (hu : Z ≤ 2^145*n^4)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), n-t ∣ 420*Z) (hg : Nat.gcd n j ∣ Z) : Z = 0 := by
  by_contra! hne
  have hd := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420^11) (Nat.pos_of_ne_zero hne))
    (paid (by omega : 8 ≤ n) hrows hg)
  have h4 : n^4 ≤ 16*((n-6)*((n-7)*((n-3)*(n-4)))) := by
    rw [show n^4 = n*(n*(n*n)) by ring, show 16*((n-6)*((n-7)*((n-3)*(n-4)))) =
      2*(n-6)*(2*(n-7)*(2*(n-3)*(2*(n-4)))) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have he : Nat.gcd n j * n^4 ≤ (16*420^11*2^145)*n^4 := by
    calc
      _ ≤ Nat.gcd n j * (16*((n-6)*((n-7)*((n-3)*(n-4))))) := Nat.mul_le_mul_left _ h4
      _ = 16 * (Nat.gcd n j * ((n-6)*((n-7)*((n-3)*(n-4))))) := by ring
      _ ≤ 16 * (420^11 * Z) := Nat.mul_le_mul_left _ hd
      _ ≤ 16 * (420^11 * (2^145*n^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
      _ = _ := by ring
  have h := Nat.le_of_mul_le_mul_right he (pow_pos (by omega : 0 < n) _)
  exact (gcd_origin300 hij hj hbad hr).not_ge (h.trans (by decide +kernel))

theorem Poly.force145 (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hbound : (P.val n j).natAbs ≤ 2^145*n^4) (h0 : P.val 0 0 = 0)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s ∈ marks n j t, P.val t s = 0) :
    P.val n j = 0 := by
  have pay {t s : ℕ} (ht : t < 8) (hs : s ≤ t) (h : P.val t s = 0) :
      Nat.gcd (n-t) (j-s) ∣ (P.val n j).natAbs := by
    have hdiv := P.grid_dvd (by omega : t ≤ n) (by omega : s ≤ j)
    rw [h, sub_zero] at hdiv
    exact Int.natAbs_dvd_natAbs.mpr hdiv
  apply Int.natAbs_eq_zero.mp
  apply Quartic025.zero145 hij hj hbad hr _ hbound _ (pay (by decide : 0 < 8) (by decide : 0 ≤ 0) h0)
  intro t ht
  have ht' : t < 8 := by simp at ht; omega
  apply row_pay hij hj hbad ht' (free hr ht)
  intro p hp s hs he
  exact pay ht' hs (hrows t ht s (mem_image.mpr ⟨p,hp,he⟩))

end Erdos699.Peaks.Eight.Quartic025
