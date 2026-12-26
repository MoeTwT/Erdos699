module

public import Erdos699.SevenLargeBands
public import Erdos699.SevenLimits

/-!
# Extending the finite exclusion with one pair of prime powers

For the four remaining orders the powers of two and five occur at
adjacent positions. The level lower bounds fix one divisor at each
position throughout a short interval of binary logarithms. An inverse
modulo the power of two then gives a lower bound for the quotient at
five, regardless of which of the consecutive factors is larger.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots

set_option exponentiation.threshold 3000000

namespace LargeCRT

private theorem blockPow_eq (p e : ℕ) : blockPow p e = p^e := by
  unfold blockPow square
  simp only [← pow_add]
  congr 1
  omega

private theorem adjacent {x y z g X Y : ℕ} (hg : 0 < g)
    (hz : z*x%y = 1 ∧ g ≤ z ∧ g+z ≤ y)
    (hX : x ∣ X) (hY : y ∣ Y) (hxy : X = Y+1 ∨ Y = X+1) : x*g ≤ X := by
  obtain ⟨u,rfl⟩ := hX
  have he : z * (x*u) % y = u % y := by
    rw [← Nat.mul_assoc, Nat.mul_mod, hz.1, one_mul, Nat.mod_mod]
  have hzero : z*Y % y = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hY _)
  apply Nat.mul_le_mul_left
  rcases hxy with hv | hv
  · rw [hv, Nat.mul_add, Nat.mul_one, Nat.add_mod, hzero, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show z < y by omega)] at he
    exact hz.2.1.trans (he.trans_le (Nat.mod_le u y))
  · have hd : y ∣ u+z := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ← he, ← Nat.add_mod, ← Nat.mul_succ, Nat.succ_eq_add_one, ← hv]
      exact hzero
    have := Nat.le_of_dvd (show 0 < u+z by omega) hd
    omega

private theorem raise_bound {a b n : ℕ} (h : Bad n) (ha : 2^a ≤ n) (hc : ok a b = true) :
    2^b ≤ n := by
  let e := a*51/80
  let f := a*3/14
  let g := b-f*30/13
  obtain ⟨hl₂,_,hl₅,_⟩ := limits h
  have h₂ : 2^e ∣ top n 7 2 := by
    have hx : (2^e)^2400 ≤ n^1533 := by
      apply le_trans _ (Nat.pow_le_pow_left ha _)
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold e; omega)
    have hlt : 2^e < top n 7 2 :=
      (Nat.pow_lt_pow_iff_left (by decide : (2400:ℕ) ≠ 0)).mp
        (hx.trans_lt (Nat.pow_lt_of_lt_clog (show 1533 < Ten.level n 7 2 by omega)))
    exact pow_dvd_pow 2 ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le
  have h₅ : 5^f ∣ top n 7 5 := by
    have hx : (5^f)^2400 ≤ n^1205 := by
      calc
        _ = (5^3)^(f*800) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
        _ ≤ (2^7)^(f*800) := Nat.pow_le_pow_left (by decide) _
        _ ≤ (2^a)^1205 := by
          rw [← pow_mul, ← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by unfold f; omega)
        _ ≤ _ := Nat.pow_le_pow_left ha _
    have hlt : 5^f < top n 7 5 :=
      (Nat.pow_lt_pow_iff_left (by decide : (2400:ℕ) ≠ 0)).mp
        (hx.trans_lt (Nat.pow_lt_of_lt_clog (show 1205 < Ten.level n 7 5 by omega)))
    exact pow_dvd_pow 5 ((Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt).le
  obtain ⟨j,hij,hj,hbad⟩ := h
  obtain ⟨ht,hd₂,_,hd₅⟩ := pattern hij hj hbad
  have hxy : n-n%25 = n-n%8+1 ∨ n-n%8 = n-n%25+1 := by
    simp only [tags, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
    omega
  have hz : 2^(f*30/13) ≤ 5^f := by
    apply (Nat.pow_le_pow_iff_left (by decide : (13:ℕ) ≠ 0)).mp
    calc
      _ ≤ (2^30)^f := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (5^13)^f := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul, Nat.mul_comm 13, pow_mul]
  simp only [ok, blockPow_eq, decide_eq_true_eq] at hc
  calc
    _ ≤ 2^(f*30/13+g) := Nat.pow_le_pow_right (by decide) (by unfold g; omega)
    _ = 2^(f*30/13)*2^g := pow_add _ _ _
    _ ≤ 5^f*2^g := Nat.mul_le_mul_right _ hz
    _ ≤ n-n%25 := adjacent (by positivity) hc (h₅.trans hd₅) (h₂.trans hd₂) hxy
    _ ≤ n := Nat.sub_le _ _

theorem Chain.bound {a b n : ℕ} (h : Bad n) (hc : Chain a b) (ha : 2^a ≤ n) : 2^b ≤ n := by
  induction hc with
  | step hr => exact raise_bound h ha hr
  | join _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)

end LargeCRT

theorem floor_large {n : ℕ} (h : Bad n) : 2^332200004 ≤ n :=
  LargeCRT.intervals.bound h (floor_of_bad h)

private theorem decimal_aux (k : ℕ) : 10^(500*k+1) < 2^(1661*k+4) := by
  rw [pow_succ, pow_mul, pow_add, pow_mul]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide +kernel) _) (by decide) (by positivity)

theorem decimal_lt {n : ℕ} (h : Bad n) : 10^100000001 < n := by
  have hx := decimal_aux 200000
  rw [show 500*200000+1 = 100000001 by decide, show 1661*200000+4 = 332200004 by decide] at hx
  exact hx.trans_le (floor_large h)

theorem decimal_large {n : ℕ} (h : Bad n) : 10^100000001 ≤ n :=
  (decimal_lt h).le

/-- The entire finite range of the public proof, including its last row. -/
theorem through_decimal {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) (hn : n ≤ 10^100000001) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hb
  exact (not_le.mpr (decimal_lt ⟨j,hij,hj,hb⟩)) hn

end Erdos699.Seven
