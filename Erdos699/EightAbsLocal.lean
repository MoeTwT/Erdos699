module

public import Erdos699.EightAbsBase
public import Erdos699.NineWeight

/-!
# Four independent prime powers in every low Taylor coefficient
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Abs
open Slots Nine Polynomial

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1000000000

private def factor (n m r p : ℕ) := p ^ min (depth n 9 p * (100*r-r/4)) (depth m 9 p)

private theorem factor_dvd {n m r p s i : ℕ} {A B D : ℤ[X]}
    (hs : s ≤ n) (ht : s ≤ m) (hn : top n 9 p ∣ n-s) (hm : top m 9 p ∣ m-s)
    (hz : ∀ j < 100*r, jet (form A B D s) s j = 0) (hi : i < r/4) :
    factor n m r p ∣ (jet (form A B D m) n i).natAbs := by
  let q := factor n m r p
  have hd : q ∣ (n-s)^(100*r-i) := by
    have hd' : q ∣ (top n 9 p)^(100*r-r/4) := by
      rw [top, ← pow_mul]
      exact pow_dvd_pow p (min_le_left _ _)
    exact hd'.trans ((pow_dvd_pow_of_dvd hn _).trans (pow_dvd_pow _ (by omega)))
  have he : q ∣ m-s := (pow_dvd_pow p (min_le_right _ _)).trans hm
  have hd' : (q:ℤ) ∣ jet (form A B D s) n i := by
    refine dvd_trans ?_ (jet_shift_dvd hs hz)
    exact_mod_cast hd
  have he' : (q:ℤ) ∣ (m:ℤ) - s := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast he
  change (q:ℤ).natAbs ∣ _
  apply Int.natAbs_dvd_natAbs.mpr
  rw [show jet (form A B D m) n i = jet (form A B D s) n i +
      ((m:ℤ)-s) * (jet B n i + ((m:ℤ)+s)*jet D n i) by rw [jet_form, jet_form]; ring]
  exact dvd_add hd' (dvd_mul_of_dvd_left he' _)

private theorem factor_lower {n m r p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hlm : n^(100*r) ≤ m) :
    n^(min (low 9 1000000 n p) (low 9 1000000 m p) * (100*r-r/4)) ≤
      (factor n m r p)^1000000 := by
  unfold factor
  rcases le_total (depth n 9 p * (100*r-r/4)) (depth m 9 p) with h | h
  · rw [min_eq_left h, pow_mul n, pow_mul p, ← pow_mul (p ^ depth n 9 p),
      Nat.mul_comm (100*r-r/4) 1000000, pow_mul (p ^ depth n 9 p)]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right hn (min_le_left _ _)).trans
      (low_pow _ _ _ hp)) _
  · rw [min_eq_right h, Nat.mul_comm (min _ _), pow_mul n]
    have hm : n^(100*r-r/4) ≤ m := (Nat.pow_le_pow_right hn (by omega : 100*r-r/4 ≤ 100*r)).trans hlm
    exact (Nat.pow_le_pow_right (Nat.pow_pos hn) (min_le_right _ _)).trans
      ((Nat.pow_le_pow_left hm _).trans (low_pow _ _ _ hp))

private theorem product_dvd {n m r Z : ℕ} (hd : ∀ p ∈ indices 8, factor n m r p ∣ Z) :
    factor n m r 2 * factor n m r 3 * factor n m r 5 * factor n m r 7 ∣ Z := by
  have hc {p q : ℕ} (h : Nat.Coprime p q) :
      Nat.Coprime (factor n m r p) (factor n m r q) := h.pow _ _
  have h23 := (hc (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
    (hd 2 (by decide)) (hd 3 (by decide))
  have h57 := (hc (by decide : Nat.Coprime 5 7)).mul_dvd_of_dvd_of_dvd
    (hd 5 (by decide)) (hd 7 (by decide))
  rw [Nat.mul_assoc _ (factor n m r 5)]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h23 h57
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨hc (by decide), hc (by decide)⟩, ⟨hc (by decide), hc (by decide)⟩⟩

theorem force_zero {n m r i : ℕ} {A B D : ℤ[X]} (hn : 0 < n) (hlm : n^(100*r) ≤ m)
    (hl : let L := low 9 1000000 n; let M := low 9 1000000 m
          2350000 ≤ min (L 2) (M 2) + min (L 3) (M 3) + min (L 5) (M 5) + min (L 7) (M 7))
    (hv : ∀ p ∈ indices 8, ∃ s : ℕ, s ≤ n ∧ s ≤ m ∧ top n 9 p ∣ n-s ∧ top m 9 p ∣ m-s ∧
      ∀ j < 100*r, jet (form A B D s) s j = 0)
    (hi : i < r/4) (hu : (jet (form A B D m) n i).natAbs^1000000 < n^(2350000*(100*r-r/4))) :
    jet (form A B D m) n i = 0 := by
  by_contra hne
  have hd (p : ℕ) (hp : p ∈ indices 8) : factor n m r p ∣ (jet (form A B D m) n i).natAbs := by
    obtain ⟨s,hs,ht,h1,h2,hz⟩ := hv p hp
    exact factor_dvd hs ht h1 h2 hz hi
  have hprod := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (product_dvd hd)
  have fh (p : ℕ) (hp : 0 < p) := factor_lower hn hp hlm
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (fh 2 (by decide)) (fh 3 (by decide))) (fh 5 (by decide))) (fh 7 (by decide))
  rw [← pow_add, ← pow_add, ← pow_add, ← mul_pow, ← mul_pow, ← mul_pow,
    ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hh
  exact hu.not_ge ((Nat.pow_le_pow_right hn (Nat.mul_le_mul_right (100*r-r/4) hl)).trans
    (hh.trans (Nat.pow_le_pow_left hprod _)))

end Erdos699.Peaks.Eight.Abs
