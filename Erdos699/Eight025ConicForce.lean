module

public import Erdos699.Eight025ConicValue
public import Erdos699.Eight025Paid
public import Erdos699.Eight025ConicThick
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Ring

/-!
# Divisibility forces the auxiliary conic to vanish

Two almost complete rows contribute two factors comparable to n.
An additional large common divisor on a third row absorbs all fixed
constants, including those from the pairwise intersections.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Conic025
open Finset

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1000000

theorem overlap {n t u x y : ℕ} (hn : 8 ≤ n) (ht : t < 8) (hu : u < 8)
    (hne : t ≠ u) (hx : x ∣ n-t) (hy : y ∣ n-u) : Nat.gcd x y ∣ 420 := by
  have h1 := (Nat.gcd_dvd_left x y).trans hx
  have h2 := (Nat.gcd_dvd_right x y).trans hy
  have hd : Nat.gcd x y ∣ Nat.dist (n-t) (n-u) :=
    dvd_add (Nat.dvd_sub h1 h2) (Nat.dvd_sub h2 h1)
  exact hd.trans ((show ∀ k ∈ range 8, 0 < k → k ∣ 420 by decide +kernel) _
    (mem_range.mpr (by unfold Nat.dist; omega)) (by unfold Nat.dist; omega))

theorem combine {x y M K : ℕ} (hx : x ∣ M) (hy : y ∣ M)
    (hc : Nat.gcd x y ∣ K) : x*y ∣ K*M := by
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul hc (Nat.lcm_dvd hx hy)

theorem three_rows {n t u v g M : ℕ} (hn : 8 ≤ n) (ht : t < 8) (hu : u < 8) (hv : v < 8)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (hg : g ∣ n-v)
    (ha : n-t ∣ M) (hb : n-u ∣ M) (hc : g ∣ M) :
    g*((n-t)*(n-u)) ∣ 420^3*M := by
  have h12 := combine ha hb (overlap hn ht hu htu (dvd_refl _) (dvd_refl _))
  have h1 := overlap hn hv ht htv.symm hg (dvd_refl _)
  have h2 := overlap hn hv hu huv.symm hg (dvd_refl _)
  rw [show 420^3*M = (420*420)*(420*M) by ring]
  exact combine (dvd_mul_of_dvd_right hc _) h12
    ((gcd_mul_dvd_mul_gcd g (n-t) (n-u)).trans (Nat.mul_dvd_mul h1 h2))

theorem value_dvd {n j r s t u v a b c d e : ℕ} (hr : r ≤ n) (hs : s ≤ j)
    (h0 : F t u v a b c d e r s = 0) :
    Nat.gcd (n-r) (j-s) ∣ (F t u v a b c d e n j).natAbs := by
  have h := grid_dvd (t:=t) (u:=u) (v:=v) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) hr hs
  rw [h0,sub_zero] at h
  exact Int.natAbs_dvd_natAbs.mpr h

theorem root_of_large {n j r s : ℕ} {P Q : ℤ} (h0 : P = 0)
    (h : ((Nat.gcd (n-r) (j-s) : ℕ) : ℤ) ∣ P - Q)
    (hbig : Q.natAbs < Nat.gcd (n-r) (j-s)) : Q = 0 := by
  rw [h0,zero_sub,dvd_neg] at h
  by_contra hne
  exact hbig.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    (Int.natAbs_dvd_natAbs.mpr h))

private theorem force_bound {n t u g C D Z : ℕ} (hn : 16 ≤ n) (ht : t < 8) (hu : u < 8)
    (hC : 0 < C) (hD : 0 < D) (hC' : C ≤ 2^950) (hD' : D ≤ 2^950)
    (hg : 2^2000 < g) (hd : g*((n-t)*(n-u)) ∣ 420^3*(C*D*Z))
    (hb : Z ≤ 2^18*n^2) : Z = 0 := by
  by_contra! hne
  have h1 := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420^3)
    (Nat.mul_pos (Nat.mul_pos hC hD) (Nat.pos_of_ne_zero hne))) hd
  have h2 : n^2 ≤ 4*((n-t)*(n-u)) := by
    rw [sq,show 4*((n-t)*(n-u)) = 2*(n-t)*(2*(n-u)) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : g * n^2 ≤ (4*420^3*(2^950*2^950)*2^18)*n^2 := by
    calc
      _ ≤ g*(4*((n-t)*(n-u))) := Nat.mul_le_mul_left _ h2
      _ = 4*(g*((n-t)*(n-u))) := by ring
      _ ≤ 4*(420^3*(C*D*Z)) := Nat.mul_le_mul_left _ h1
      _ ≤ 4*(420^3*((2^950*2^950)*(2^18*n^2))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hC' hD') hb))
      _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact hg.not_ge ((Nat.le_of_mul_le_mul_right h3 (pow_pos (by omega : 0 < n) _)).trans (by decide))

theorem force {n j t u v a b c d e : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (ht : t < 8) (hu : u < 8) (hv : v < 8) (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hab : a < b) (hb : b ≤ t) (hcd : c < d) (hd : d ≤ u) (he : e ≤ v)
    (hpa : ∀ Z : ℕ, Nat.gcd (n-t) (j-a) ∣ Z → Nat.gcd (n-t) (j-b) ∣ Z →
      ∃ C : ℕ, 0 < C ∧ C ≤ 2^950 ∧ n-t ∣ C*Z)
    (hpc : ∀ Z : ℕ, Nat.gcd (n-u) (j-c) ∣ Z → Nat.gcd (n-u) (j-d) ∣ Z →
      ∃ C : ℕ, 0 < C ∧ C ≤ 2^950 ∧ n-u ∣ C*Z)
    (hge : 2^2000 < Nat.gcd (n-v) (j-e)) : F t u v a b c d e n j = 0 := by
  let P := F t u v a b c d e
  have hpay (r s : ℕ) (hr : r < 8) (hs : s ≤ r) (h : P r s = 0) :
      Nat.gcd (n-r) (j-s) ∣ (P n j).natAbs :=
    value_dvd (by omega) (by omega) h
  obtain ⟨C,hC,hC',h1⟩ := hpa _ (hpay t a ht (by omega) (by unfold P F H; ring))
    (hpay t b ht hb (by unfold P F H; ring))
  obtain ⟨D,hD,hD',h2⟩ := hpc _ (hpay u c hu (by omega) (by unfold P F H; ring))
    (hpay u d hu hd (by unfold P F H; ring))
  have h3 := hpay v e hv he (by unfold P F; ring)
  have hdiv : Nat.gcd (n-v) (j-e) * ((n-t)*(n-u)) ∣ 420^3*(C*D*(P n j).natAbs) := by
    apply three_rows (by omega) ht hu hv htu htv huv (Nat.gcd_dvd_left _ _)
    · rw [Nat.mul_comm C, Nat.mul_assoc]
      exact dvd_mul_of_dvd_right h1 _
    · rw [Nat.mul_assoc]
      exact dvd_mul_of_dvd_right h2 _
    exact dvd_mul_of_dvd_right h3 _
  exact Int.natAbs_eq_zero.mp (force_bound (by omega) ht hu hC hD hC' hD' hge hdiv
    (value_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) le_rfl (by omega)))

end Erdos699.Peaks.Eight.Conic025
