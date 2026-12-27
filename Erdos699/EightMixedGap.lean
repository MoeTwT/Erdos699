module

public import Erdos699.EightMixedInterp
public import Erdos699.EightAbsGap
import all Erdos699.EightAbsGap
import all Erdos699.EightAbsLocal

/-!
# An absolute gap for rows with independent small-prime positions

For each prime the interpolation conditions are imposed at its pair
of positions. Shifting the first variable contributes a large power
of n-s and shifting the second contributes a factor of m-t.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight
open Slots Nine Abs Polynomial

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

namespace MixedAbs

private theorem factor_dvd {n m r p s t i : ℕ} {A B D : ℤ[X]}
    (hs : s ≤ n) (ht : t ≤ m) (hn : top n 9 p ∣ n-s) (hm : top m 9 p ∣ m-t)
    (hz : ∀ j < r, jet (form A B D t) s j = 0) (hi : i < (r/510+3)) :
    factor n m r p ∣ (jet (form A B D m) n i).natAbs := by
  let q := factor n m r p
  have hd : q ∣ (n-s)^(r-i) := by
    have hd' : q ∣ (top n 9 p)^(r-(r/510+3)) := by
      rw [top, ← pow_mul]
      exact pow_dvd_pow p (min_le_left _ _)
    exact hd'.trans ((pow_dvd_pow_of_dvd hn _).trans (pow_dvd_pow _ (by omega)))
  have he : q ∣ m-t := (pow_dvd_pow p (min_le_right _ _)).trans hm
  have hd' : (q:ℤ) ∣ jet (form A B D t) n i := by
    refine dvd_trans ?_ (jet_shift_dvd hs hz)
    exact_mod_cast hd
  have he' : (q:ℤ) ∣ (m:ℤ) - t := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast he
  change (q:ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  rw [show jet (form A B D m) n i = jet (form A B D t) n i +
      ((m:ℤ)-t) * (jet B n i + ((m:ℤ)+t)*jet D n i) by rw [jet_form, jet_form]; ring]
  exact dvd_add hd' (dvd_mul_of_dvd_left he' _)

theorem force_zero {n m r i : ℕ} {A B D : ℤ[X]} (hn : 0 < n) (hlm : n^(r-(r/510+3)) ≤ m)
    (hl : let L := low 9 1000000 n; let M := low 9 1000000 m
          2350000 ≤ min (L 2) (M 2) + min (L 3) (M 3) + min (L 5) (M 5) + min (L 7) (M 7))
    (hv : ∀ p ∈ indices 8, ∃ s t : ℕ, s ≤ n ∧ t ≤ m ∧ top n 9 p ∣ n-s ∧ top m 9 p ∣ m-t ∧
      ∀ j < r, jet (form A B D t) s j = 0)
    (hi : i < (r/510+3)) (hu : (jet (form A B D m) n i).natAbs^1000000 < n^(2350000*(r-(r/510+3)))) :
    jet (form A B D m) n i = 0 := by
  by_contra hne
  have hd (p : ℕ) (hp : p ∈ indices 8) : factor n m r p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨s,t,hs,ht,h1,h2,hz⟩ := hv p hp
    exact factor_dvd hs ht h1 h2 hz hi
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (product_dvd hd)
  have fh (p : ℕ) (hp : 0 < p) := factor_lower hn hp hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow,
    ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hh
  exact hu.not_ge ((Nat.pow_le_pow_right hn (Nat.mul_le_mul_right (r-(r/510+3)) hl)).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

end MixedAbs

theorem mixed_abs_gap {n m j k r : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hl : let L := Nine.low 9 1000000 n; let M := Nine.low 9 1000000 m
          2350000 ≤ min (L 2) (M 2) + min (L 3) (M 3) + min (L 5) (M 5) + min (L 7) (M 7))
    (hr : 397 ≤ r) (hlm : n^(r-(3+min 1 (r/510))) ≤ m) (hum : m < n^(r-(2+min 1 (r/510)))) : False := by
  have hp : ∀ a, primeAt a ∈ indices 8 := by decide +kernel
  let s := fun a => n % (primeAt a)^3
  let t := fun a => m % (primeAt a)^3
  have hs (a : Fin 4) : s a < 8 := (abs_position hij hj hbad (hp a)).1
  have ht (a : Fin 4) : t a < 8 := (abs_position hik hk hbad' (hp a)).1
  obtain ⟨A,B,D,hA,hB,hD,ha,hb,hd,hne,hz⟩ := MixedAbs.interpolate hr s t hs ht
  have hn1 : 1 < n := by omega
  have hn := large hij hj hbad
  apply wronskian_impossible hr hn hlm hA hB hD ha hb hd hne
  apply jet_dvd
  intro i hi
  have hlower : n^(r-(r/510+3)) ≤ m :=
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn1) (by omega : r-(r/510+3) ≤ r-(3+min 1 (r/510)))).trans hlm
  refine MixedAbs.force_zero (r:=r) (Nat.zero_lt_of_lt hn1) hlower hl ?_ hi
    (Abs.height hn hn1 hr hum hA hB hD ha hb hd i)
  intro p hp'
  obtain ⟨a,ha'⟩ : ∃ a : Fin 4, primeAt a = p := by
    rcases four_cases hp' with rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨n % p^3, m % p^3, Nat.mod_le _ _, Nat.mod_le _ _,
    (abs_position hij hj hbad hp').2, (abs_position hik hk hbad' hp').2, ?_⟩
  simpa only [s,t,ha'] using hz a

end Erdos699.Peaks.Eight
