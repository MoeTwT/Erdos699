module

public import Erdos699.PeakDivisor
public import Erdos699.EightResidualCarry
public import Mathlib.NumberTheory.Chebyshev
import all Erdos699.EightResidualCarry

/-!
# A divisibility relation between two separated columns

In a window of i consecutive numerator factors, the peak for each
prime occurs at an offset t < i. At the first power greater than
d + i - 1 the two columns with gap d ≥ i cannot both have residue
at most t. Once a carry starts on that side, it persists up to the peak.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SoloPrime
open Slots

set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem peak_carries {n p t x b e : ℕ} (hp : p.Prime) (hx : x ≤ n)
    (ht : t < n) (hd : p^e ∣ n-t) (h : t < x % p^(b+1)) :
    p^(e-b) ∣ n.choose x := by
  apply Residual.band_dvd hp hx
  intro r hr he
  have heq : n % p^r = t % p^r :=
    ((Nat.modEq_iff_dvd' ht.le).mpr ((pow_dvd_pow _ he).trans hd)).symm
  rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow p hr)] at h
  exact heq.trans_lt ((Nat.mod_le _ _).trans_lt (h.trans_le (Nat.mod_le _ _)))

theorem separated_columns {n i x d : ℕ} (hi : 0 < i) (hd : i ≤ d) (hx : x+d ≤ n) :
    i * n.choose i ∣ Nat.lcmUpto (d+i-1) * Nat.lcm (n.choose x) (n.choose (x+d)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpw
  let b := Nat.log p (d+i-1)
  have hsmall : p^b ∣ Nat.lcmUpto (d+i-1) := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).mpr
    rw [Nat.factorization_lcmUpto _ hp]
  have hni : i ≤ n := by omega
  have he := ((hp.pow_dvd_iff_le_factorization
    (mul_ne_zero hi.ne' (Nat.choose_ne_zero hni))).mp hpw).trans (PeakDivisor.index_order hi hni hp)
  obtain ⟨t,ht,hpt⟩ := locate hi n p
  have hpow := (pow_dvd_pow p he).trans hpt
  have hv : p^(e-b) ∣ Nat.lcm (n.choose x) (n.choose (x+d)) := by
    by_cases hs : t < x % p^(b+1)
    · exact Nat.dvd_lcm_of_dvd_left (peak_carries hp (by omega) (by omega) hpow hs) _
    have hq : d+i-1 < p^(b+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    have hright : t < (x+d) % p^(b+1) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < p^(b+1)),
        Nat.mod_eq_of_lt (by omega : x % p^(b+1) + d < p^(b+1))]
      exact (ht.trans_le hd).trans_le (Nat.le_add_left _ _)
    exact Nat.dvd_lcm_of_dvd_right (peak_carries hp hx (by omega) hpow hright) _
  apply dvd_trans _ (Nat.mul_dvd_mul hsmall hv)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem eight_apart {n x : ℕ} (hx : x+8 ≤ n) :
    n.choose 8 ∣ 45045 * Nat.lcm (n.choose x) (n.choose (x+8)) := by
  have h := separated_columns (i:=8) (by decide) le_rfl hx
  rw [show Nat.lcmUpto (8+8-1) = 8*45045 by decide +kernel, Nat.mul_assoc] at h
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp h

end Erdos699.Peaks.Eight.SoloPrime
