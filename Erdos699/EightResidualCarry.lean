module

public import Erdos699.EightResidualDivisor

/-!
# Recovering a divisor of the binomial coefficient from each residual power

A prime power at offset t contributes a carry at every level above
the largest shared order. The argument also applies to the other index
of the gcd, with a small initial block of levels omitted.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Finset

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem band_dvd {n j p b d : ℕ} (hp : p.Prime) (hj : j ≤ n)
    (hs : ∀ r, b < r → r ≤ d → n % p^r < j % p^r) :
    p^(d-b) ∣ n.choose j := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne').mpr
  rw [Nat.factorization_choose hp hj (b := max d (Nat.log p n) + 1) (by omega)]
  refine le_trans (show d-b ≤ (Ico (b+1) (d+1)).card by
    rw [Nat.card_Ico]; omega) (card_le_card ?_)
  intro r hr
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  by_contra! h
  have heq := Nat.add_mod j (n-j) (p^r)
  rw [Nat.add_sub_of_le hj, Nat.mod_eq_of_lt h] at heq
  exact (hs r hl (by omega)).not_ge (heq ▸ Nat.le_add_right _ _)

theorem residual_carry {n j p t r : ℕ} (hp : p.Prime) (ht : t < n)
    (hd : top n 8 p ∣ n-t) (ha : shared n j t p < r) (hb : r ≤ depth n 8 p) :
    t < j % p^r := by
  by_contra! h
  let u := j % p^r
  have hg : p^r ∣ Nat.gcd (n-t) (j-u) :=
    Nat.dvd_gcd ((pow_dvd_pow p hb).trans hd) (Nat.dvd_sub_mod j)
  have hg0 : 0 < Nat.gcd (n-t) (j-u) := Nat.gcd_pos_of_pos_left _ (by omega)
  apply ha.not_ge
  exact ((hp.pow_dvd_iff_le_factorization hg0.ne').mp hg).trans
    (le_sup (f:=fun v => (Nat.gcd (n-t) (j-v)).factorization p)
      (mem_range.mpr (Nat.lt_succ_of_le h)))

theorem residual_dvd_choose {n j p t : ℕ} (hp : p.Prime) (hj : j ≤ n) (ht : t < n)
    (hd : top n 8 p ∣ n-t) : remainderPow n j t p ∣ n.choose j := by
  apply band_dvd hp hj
  intro r ha hb
  have hr : n % p^r = t % p^r :=
    ((Nat.modEq_iff_dvd' ht.le).mpr ((pow_dvd_pow p hb).trans hd)).symm
  exact hr.trans_lt ((Nat.mod_le _ _).trans_lt (residual_carry hp ht hd ha hb))

theorem residual_dvd_gcd {n j p t k b : ℕ} (hp : p.Prime) (hj : j ≤ n) (ht : t < k)
    (hk : k ≤ n) (hd : top n 8 p ∣ n-t)
    (hc : ∀ r, b < r → p^r ≤ k → t % p^r < k % p^r) :
    remainderPow n j t p ∣ p^b * Nat.gcd (n.choose k) (n.choose j) := by
  have hK : p^(depth n 8 p-b) ∣ n.choose k := by
    apply band_dvd hp hk
    intro r ha hb
    have he : n % p^r = t % p^r :=
      ((Nat.modEq_iff_dvd' (ht.le.trans hk)).mpr ((pow_dvd_pow p hb).trans hd)).symm
    rw [he]
    rcases le_or_gt (p^r) k with hl | hl
    · exact hc r ha hl
    rw [Nat.mod_eq_of_lt hl]
    exact (Nat.mod_le _ _).trans_lt ht
  rw [← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · refine dvd_trans ?_ (Nat.mul_dvd_mul (dvd_refl (p^b)) hK)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  exact dvd_mul_of_dvd_right (residual_dvd_choose hp hj (ht.trans_le hk) hd) _

theorem residual_dvd_gcd_above {n j p t k b : ℕ} (hp : p.Prime) (hj : j ≤ n) (ht : t < k)
    (hk : k ≤ n) (hd : top n 8 p ∣ n-t) (hc : k < p^(b+1)) :
    remainderPow n j t p ∣ p^b * Nat.gcd (n.choose k) (n.choose j) :=
  residual_dvd_gcd hp hj ht hk hd fun _ hr hl =>
    (hc.not_ge ((Nat.pow_le_pow_right hp.pos hr).trans hl)).elim

end Erdos699.Peaks.Eight.Residual
