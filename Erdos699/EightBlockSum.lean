module

public import Mathlib

/-! # A simultaneous congruence for the next blocks of digits

At the full power of a prime dividing m, only that prime's summand
contributes. The full prime powers are pairwise coprime and multiply to m.
-/

@[expose] public section
namespace Erdos699.BlockSum
open Finset
set_option Elab.async false

def power (m p : ℕ) := p ^ m.factorization p

def block (m p : ℕ) := (2 * (m / power m p)) % power m p

def total (m : ℕ) (w : ℕ → ℕ) := ∑ p ∈ m.primeFactors, w p * (2 * (m / power m p))

theorem power_pos {m p : ℕ} (hp : p ∈ m.primeFactors) : 0 < power m p :=
  pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem power_dvd {m p : ℕ} (hp : p ∈ m.primeFactors) : power m p ∣ m := by
  obtain ⟨h,_,hm⟩ := Nat.mem_primeFactors.mp hp
  exact (h.pow_dvd_iff_le_factorization hm).mpr le_rfl

private theorem powers_coprime {m p q : ℕ} (hp : p ∈ m.primeFactors)
    (hq : q ∈ m.primeFactors) (hne : p ≠ q) : Nat.Coprime (power m p) (power m q) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne)

theorem simultaneous {m : ℕ} (hm : 0 < m) (w : ℕ → ℕ) (D : ℕ)
    (hw : ∀ p ∈ m.primeFactors, w p * block m p = D) : total m w ≡ D [MOD m] := by
  have hprod : (m : ℤ) = ∏ p ∈ m.primeFactors, (power m p : ℤ) := by
    rw [← Nat.cast_prod]
    exact congrArg (fun a : ℕ => (a : ℤ)) (Nat.prod_primeFactors_pow_factorization hm.ne')
  rw [Nat.modEq_iff_dvd,hprod]
  refine prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hne
    exact (powers_coprime hp hq hne).isCoprime
  intro p hp
  apply Nat.modEq_iff_dvd.mp
  have hterm : w p * (2 * (m / power m p)) ≡ D [MOD power m p] := by
    rw [← hw p hp]
    exact (Nat.mod_modEq _ _).symm.mul_left (w p)
  have hrest : (∑ q ∈ m.primeFactors.erase p, w q * (2 * (m / power m q))) ≡
      0 [MOD power m p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine dvd_sum fun q hq => ?_
    obtain ⟨hne,hqm⟩ := mem_erase.mp hq
    have hd : power m p ∣ m / power m q := by
      apply (powers_coprime hp hqm hne.symm).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' (power_dvd hqm)]
      exact power_dvd hp
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  rw [total,← add_sum_erase _ _ hp]
  simpa only [Nat.add_zero] using hterm.add hrest

end Erdos699.BlockSum
