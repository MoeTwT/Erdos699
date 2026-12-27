module

public import Erdos699.EightSquareLocal
import Mathlib.Tactic

/-!
# Joint local account for three consecutive integers
-/

@[expose] public section
noncomputable section
namespace Erdos699.CyclicEight.Squares
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
set_option maxHeartbeats 900000

private theorem part (p : Nat.Primes) {r e x m : ℕ} (hr : r.Prime) (hm : 0 < m)
    (h : r^e * x^2 ∣ m) :
    (if p.val = r then e else 0) + 2*x.factorization p.val ≤ m.factorization p.val := by
  have hpos := (Nat.pos_of_dvd_of_pos h hm).ne'
  have hle := (Nat.factorization_le_iff_dvd hpos hm.ne').mpr h p.val
  have hx : x^2 ≠ 0 := right_ne_zero_of_mul hpos
  rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hx, hr.factorization_pow,
    Nat.factorization_pow, add_apply, smul_apply, smul_eq_mul] at hle
  by_cases he : p.val = r
  · simpa only [he, ite_true, Finsupp.single_eq_same] using hle
  · simpa only [ite_eq_right he, Finsupp.single_eq_of_ne he] using hle

private theorem separate (p : Nat.Primes) {n : ℕ} (hn : 2 < n) :
    (n.factorization p.val ≤ 1 ∨ (n-2).factorization p.val ≤ 1) ∧
    ((n-1).factorization p.val = 0 ∨
      (n.factorization p.val = 0 ∧ (n-2).factorization p.val = 0)) := by
  have hp := p.property.two_le
  constructor
  · by_contra! h
    have hL := (p.property.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr
      (show 2 ≤ n.factorization p.val by omega)
    have hR := (p.property.pow_dvd_iff_le_factorization (by omega : n-2 ≠ 0)).mpr
      (show 2 ≤ (n-2).factorization p.val by omega)
    have hd : p.val^2 ∣ 2 := by
      simpa only [Nat.sub_sub_self (by omega : 2 ≤ n)] using Nat.dvd_sub hL hR
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := Nat.pow_le_pow_left hp 2
    omega
  · by_cases h : p.val ∣ n-1
    · right
      have h1 : ¬p.val ∣ 1 := p.property.not_dvd_one
      constructor
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro he
        apply h1
        rw [← show n - (n-1) = 1 by omega]
        exact Nat.dvd_sub he h
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro he
        apply h1
        rw [← show n-1-(n-2) = 1 by omega]
        exact Nat.dvd_sub h he
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)

theorem gain (p : Nat.Primes) (short : Bool) {z : ℤ} {n a b d U V W : ℕ}
    (hn : 2 < n) (hz : z.natAbs = n-1)
    (hzW : (z - Shape.ε short).natAbs = n-2)
    (hzU : (z - Shape.ε (!short)).natAbs = n)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (hU : 3^b * U^2 ∣ n) (hV : 7^d * V^2 ∣ n-1) (hW : 2^a * W^2 ∣ n-2) :
    Shape.Local .hex p 3 (z : PadicAlgCl p.val)
      (rate short * ((W.factorization p.val : ℝ) + (if p.val = 2 then (a:ℝ)-1 else 0)) +
       rate (!short) * ((U.factorization p.val : ℝ) + (if p.val = 3 then (b:ℝ)-3 else 0)) +
       ((V.factorization p.val : ℝ) + (2/3:ℝ) *
        ((if p.val = 7 then (d:ℝ) else 0) - (n-1).factorization p.val))) := by
  have hL := part p Nat.prime_three (by omega) hU
  have hM := part p (by decide : Nat.Prime 7) (by omega) hV
  have hR := part p Nat.prime_two (by omega) hW
  obtain ⟨hLR,hMLR⟩ := separate p hn
  by_cases h : 2 ≤ n.factorization p.val
  · have hm : (n-1).factorization p.val = 0 := by omega
    have hn2 : p.val ≠ 2 := by intro he; rw [ite_eq_left he] at hR; omega
    have hn7 : p.val ≠ 7 := by intro he; rw [ite_eq_left he] at hM; omega
    have hw : W.factorization p.val = 0 := by omega
    have hv : V.factorization p.val = 0 := by omega
    simp only [ite_eq_right hn2, ite_eq_right hn7, hw, hv, hm, Nat.cast_zero, add_zero, mul_zero,
      zero_add, sub_zero]
    apply signal p (!short) (by omega) (k:=n.factorization p.val)
      (by rw [hzU]; exact Nat.ordProj_dvd _ _)
    · split
      · have hbr : (3:ℝ) ≤ b := by exact_mod_cast hb
        exact add_nonneg (by positivity) (sub_nonneg.mpr hbr)
      · positivity
    · intro hp
      rw [ite_eq_right hp]
      exact_mod_cast show U.factorization p.val + 0 + 1 ≤ n.factorization p.val by omega
    · intro hp
      rw [ite_eq_left hp]
      rw [ite_eq_left hp] at hL
      have hl : (U.factorization p.val:ℝ) + b ≤ n.factorization p.val := by
        exact_mod_cast show U.factorization p.val + b ≤ n.factorization p.val by omega
      linarith only [hl]
  by_cases h' : 2 ≤ (n-2).factorization p.val
  · have hm : (n-1).factorization p.val = 0 := by omega
    have hn3 : p.val ≠ 3 := by intro he; rw [ite_eq_left he] at hL; omega
    have hn7 : p.val ≠ 7 := by intro he; rw [ite_eq_left he] at hM; omega
    have hu : U.factorization p.val = 0 := by omega
    have hv : V.factorization p.val = 0 := by omega
    simp only [ite_eq_right hn3, ite_eq_right hn7, hu, hv, hm, Nat.cast_zero, add_zero, mul_zero,
      sub_zero]
    apply signal p short (by omega) (k:=(n-2).factorization p.val)
      (by rw [hzW]; exact Nat.ordProj_dvd _ _)
    · split
      · have har : (1:ℝ) ≤ a := by exact_mod_cast show 1 ≤ a by omega
        exact add_nonneg (by positivity) (sub_nonneg.mpr har)
      · positivity
    · intro _
      by_cases hp : p.val = 2
      · rw [ite_eq_left hp]
        rw [ite_eq_left hp] at hR
        have hl : (W.factorization p.val:ℝ) + a ≤ (n-2).factorization p.val := by
          exact_mod_cast show W.factorization p.val + a ≤ (n-2).factorization p.val by omega
        linarith only [hl]
      · rw [ite_eq_right hp]
        exact_mod_cast show W.factorization p.val + 0 + 1 ≤ (n-2).factorization p.val by omega
    · exact fun hp => (hn3 hp).elim
  have hn2 : p.val ≠ 2 := by intro he; rw [ite_eq_left he] at hR; omega
  have hn3 : p.val ≠ 3 := by intro he; rw [ite_eq_left he] at hL; omega
  have hu : U.factorization p.val = 0 := by omega
  have hw : W.factorization p.val = 0 := by omega
  simp only [ite_eq_right hn2, ite_eq_right hn3, hw, hu, Nat.cast_zero, add_zero, mul_zero, zero_add]
  have hmid := middle p hn3 (z:=z) (by omega) (d:=if p.val = 7 then d else 0)
    (v:=V.factorization p.val) (by split <;> omega) (by rwa [hz])
  simpa only [hz, Nat.cast_ite, Nat.cast_zero] using hmid

end Erdos699.CyclicEight.Squares
