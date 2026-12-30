module

public import Erdos699.EightLiftPrice
public import Erdos699.EightLiftDeficit
import all Erdos699.EightExactRowProduct

/-! # Exact remaining orders after using the weighted frame

Every prime sees the valuation of the entire frame, including the
actual weight of each extra power. The product of the remaining
prime powers is the least positive multiplier that pays every target.
It divides the supplement computed using the least local weight.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2200000

def arrearsOrder (n j : ℕ) (a b w : ℕ → ℕ) (p : ℕ) :=
  depth n 8 p * targetOrder a b w (slot n p) (j % top n 8 p) -
    (frame n j a b w).factorization p

def arrears (n j : ℕ) (a b w : ℕ → ℕ) :=
  ∏ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p), p ^ arrearsOrder n j a b w p

theorem arrears_pos (n j : ℕ) (a b w : ℕ → ℕ) : 0 < arrears n j a b w := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem arrears_factorization (n j : ℕ) (a b w : ℕ → ℕ) (p : ℕ) :
    (arrears n j a b w).factorization p =
      if p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p)
      then arrearsOrder n j a b w p else 0 := by
  unfold arrears
  rw [E699Whole.prime_product_factorization _
    (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)]

variable {n j Z p : ℕ} {a b w : ℕ → ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

private theorem paid_at_prime (hp : p.Prime) (hZ : 0 < Z) :
    top n 8 p ^ targetOrder a b w (slot n p) (j % top n 8 p) ∣ frame n j a b w * Z ↔
      p ^ arrearsOrder n j a b w p ∣ Z := by
  have hf := (frame_pos hij hj hbad a b w).ne'
  rw [top,← pow_mul,hp.pow_dvd_iff_le_factorization (mul_ne_zero hf hZ.ne'),
    Nat.factorization_mul hf hZ.ne',add_apply,hp.pow_dvd_iff_le_factorization hZ.ne',
    arrearsOrder,top]
  omega

theorem paid_iff_arrears_dvd (hZ : 0 < Z) :
    paid n j Z a b w ↔ arrears n j a b w ∣ Z := by
  constructor
  · intro h
    unfold arrears
    apply RowProduct.combine
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hne).pow _ _
    intro p hmem
    obtain ⟨hp',h8⟩ := mem_filter.mp hmem
    obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hp'
    have he : 0 < depth n 8 p :=
      ((hp.dvd_iff_one_le_factorization hz).mp hd).trans (short_valuation (by omega) hp)
    exact (paid_at_prime hij hj hbad hp hZ).mp
      (h p (slot n p) hp h8 (slot_lt n p) (slot_dvd n p) he)
  intro h p t hp hp8 ht hd he
  obtain ⟨hlabel,_,hchoose⟩ := label_of_top hij hj hbad hp hp8 ht hd he
  have hm : p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hchoose,Nat.choose_ne_zero (by omega)⟩,hp8⟩
  rw [← hlabel]
  apply (paid_at_prime hij hj hbad hp hZ).mpr
  exact (dvd_prod_of_mem (fun q => q ^ arrearsOrder n j a b w q) hm).trans h

theorem arrears_paid (a b w : ℕ → ℕ) :
    paid n j (arrears n j a b w) a b w :=
  (paid_iff_arrears_dvd hij hj hbad (arrears_pos n j a b w)).mpr (dvd_refl _)

theorem arrears_dvd_deficit (a b w : ℕ → ℕ) :
    arrears n j a b w ∣ deficit n j a b w :=
  (paid_iff_arrears_dvd hij hj hbad (deficit_pos n j a b w)).mp
    (funded_paid hij hj hbad (deficit_funded hij hj hbad a b w))

end Erdos699.Peaks.Eight.LiftDigit
