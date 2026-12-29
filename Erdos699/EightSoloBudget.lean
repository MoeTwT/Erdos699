module

public import Erdos699.EightSoloSupport
public import Erdos699.Eight025QuarticForce
import all Erdos699.Eight025CubicForce
import all Erdos699.Eight025QuarticForce
import Mathlib.Tactic.Ring

/-!
# Absorbing a common multiplier in the cubic and quartic tests

The label at the extra offset supplies more than 12000 bits. After
allowing 9280 bits for omitted points there is room for the height,
the common divisors of pairs of offsets, and one two-label row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset Cubic025

set_option Elab.async false
set_option exponentiation.threshold 20000
set_option maxHeartbeats 1800000

variable {n j t u v w Z : ℕ}

theorem cubic_budget {d H : ℕ} (hn : 16 ≤ n) (ho : Cubic025.ordering t u v w)
    (hH : 0 < H) (hlim : H ≤ 2^950)
    (hg : 2^12000 < d) (hd : d ∣ n-v) (hz : d ∣ Z)
    (h1 : n-t ∣ 420*(loss n j*Z)) (h2 : n-u ∣ 420*(loss n j*Z))
    (h3 : n-w ∣ 420*(H*(loss n j*Z))) (hb : Z ≤ 2^60*n^3) : Z = 0 := by
  have aux : 420*(loss n j*Z) ∣ 420*(H*(loss n j*Z)) :=
    Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  have hd' := four_rows (t:=t) (u:=u) (w:=w) (v:=v) (by omega : 8 ≤ n)
    (by unfold Cubic025.ordering at ho; omega) hd (h1.trans aux) (h2.trans aux) h3
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hz _) _) _)
  rw [← Nat.mul_assoc H] at hd'
  have hbudget : 2^150*(H*loss n j) < d := by
    apply lt_of_le_of_lt _ hg
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hlim (loss_le n j))).trans (by decide +kernel)
  exact Cubic025.force_bound (t:=t) (u:=u) (w:=w) hn
    (by unfold Cubic025.ordering at ho; omega) hbudget
    (Nat.mul_pos hH (loss_pos (by omega))) hd' hb

theorem trace_budget (hn : 16 ≤ n) (ho : Cubic025.ordering t u v w)
    (hg : 2^12000 < Nat.gcd n j)
    (h1 : n-t ∣ 420*(loss n j*Z)) (h2 : n-u ∣ 420*(loss n j*Z))
    (h3 : n-v ∣ 420*(loss n j*Z)) (hz : Nat.gcd n j ∣ Z) (hb : Z ≤ 2^60*n^3) : Z = 0 := by
  unfold Cubic025.ordering at ho
  have hd := four_rows (v:=0) (by omega : 8 ≤ n) (by omega)
    (Nat.gcd_dvd_left n j) h1 h2 h3 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hz _) _)
  have hbudget : 2^150*loss n j < Nat.gcd n j :=
    ((Nat.mul_le_mul_left _ (loss_le n j)).trans (by decide +kernel : 2^150*2^9280 ≤ 2^12000)).trans_lt hg
  exact Cubic025.force_bound (t:=t) (u:=u) (w:=v) hn (by omega)
    hbudget (loss_pos (by omega)) hd hb

theorem quartic_budget (hn : 16 ≤ n) (hg : 2^12000 < Nat.gcd n j)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), n-t ∣ 420*(loss n j*Z))
    (hz : Nat.gcd n j ∣ Z) (hu : Z ≤ 2^80*n^4) : Z = 0 := by
  by_contra! hne
  have hd := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 420^11)
      (Nat.mul_pos (loss_pos (by omega)) (Nat.pos_of_ne_zero hne)))
    (Quartic025.paid (by omega : 8 ≤ n) hrows (dvd_mul_of_dvd_right hz _))
  have h4 : n^4 ≤ 16*((n-6)*((n-7)*((n-3)*(n-4)))) := by
    rw [show n^4 = n*(n*(n*n)) by ring, show 16*((n-6)*((n-7)*((n-3)*(n-4)))) =
      2*(n-6)*(2*(n-7)*(2*(n-3)*(2*(n-4)))) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have he : Nat.gcd n j * n^4 ≤ (16*420^11*2^9280*2^80)*n^4 := by
    calc
      _ ≤ Nat.gcd n j * (16*((n-6)*((n-7)*((n-3)*(n-4))))) := Nat.mul_le_mul_left _ h4
      _ = 16 * (Nat.gcd n j * ((n-6)*((n-7)*((n-3)*(n-4))))) := by ring
      _ ≤ 16 * (420^11 * (loss n j*Z)) := Nat.mul_le_mul_left _ hd
      _ ≤ 16 * (420^11 * (2^9280*(2^80*n^4))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (loss_le n j) hu))
      _ = _ := by simp only [Nat.mul_assoc]
  have h := Nat.le_of_mul_le_mul_right he (pow_pos (by omega : 0 < n) _)
  exact hg.not_ge (h.trans (by decide +kernel))

end Erdos699.Peaks.Eight.Solo
