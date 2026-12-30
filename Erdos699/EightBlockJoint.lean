module

public import Erdos699.EightBlockSum
public import Erdos699.EightBlockDigits
public import Erdos699.EightBlockSize
public import Erdos699.EightAdaptCount
public import Erdos699.EightPascalDigitCut

/-! # The second blocks at offset three have a joint congruence

For m = (n-3)/2 the cofactor defining the block is twice m/q.
A common multiple D of the blocks determines positive weights D/d.
The same weights must work modulo every full prime power of m.
-/

@[expose] public section
namespace Erdos699.BlockSum
open Finset PascalBlock Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
open Peaks.Eight.Quint Peaks.Eight.Quint.Pencil
set_option Elab.async false
set_option maxHeartbeats 2500000

def digit (n p : ℕ) := (n % (power (oddThird n) p)^2) / power (oddThird n) p

theorem decompose {n : ℕ} (hn : 3 ≤ n) (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n = 2 * oddThird n + 3 := by
  have h : n % 8 = 5 := congrArg (fun u => u.a) hr
  unfold oddThird
  omega

theorem prime_info {n p : ℕ} (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hp : p ∈ (oddThird n).primeFactors) :
    p.Prime ∧ 8 < p ∧ p ≤ power (oddThird n) p := by
  obtain ⟨h,d,h₀⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨h,oddThird_large hr h d,Nat.le_self_pow (h.factorization_pos_of_dvd h₀ d).ne' p⟩

theorem digit_eq {n p : ℕ} (hn : 3 ≤ n) (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hp : p ∈ (oddThird n).primeFactors) : digit n p = block (oddThird n) p := by
  have hq := (prime_info hr hp).2
  unfold digit block
  conv_lhs => lhs; lhs; rw [decompose hn hr]
  exact high_block (by omega) (power_dvd hp)

theorem digit_pos {n p : ℕ} (hn : 3 ≤ n) (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hp : p ∈ (oddThird n).primeFactors) : 0 < digit n p := by
  obtain ⟨h,d,h₀⟩ := Nat.mem_primeFactors.mp hp
  have h8 := oddThird_large hr h d
  rw [digit_eq hn hr hp,block]
  apply Nat.pos_of_ne_zero
  intro he
  have hdiv : p ∣ 2 * (oddThird n / power (oddThird n) p) :=
    dvd_trans (Nat.dvd_ordProj_of_dvd h₀ h d) (Nat.dvd_of_mod_eq_zero he)
  rcases h.dvd_mul.mp hdiv with h₂|hrest
  · have := Nat.le_of_dvd (by decide : 0 < 2) h₂
    omega
  exact Nat.not_dvd_ordCompl h h₀ hrest

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem at_least_two : 2 ≤ (oddThird n).primeFactors.card := by
  have hg := LiftDigit.central_gap hij hj hbad
  have hn := decompose (by omega) hr
  let m := oddThird n
  have hlarge : j < m := by unfold m; omega
  have hm : m ≠ 0 := by omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩
  have h8 := oddThird_large hr hp hd
  by_contra! he
  change m.primeFactors.card < 2 at he
  obtain ⟨r,hr'⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by
    have := card_pos.mpr ⟨p,hmem⟩
    omega)
  have heq : p = r := mem_singleton.mp (hr' ▸ hmem : p ∈ ({r} : Finset ℕ))
  subst r
  have hm' := Nat.prod_primeFactors_pow_factorization hm
  rw [hr',prod_singleton] at hm'
  have he' : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hd
  have hmod : n % m = 3 := by
    rw [show n = 2*m+3 from hn,Nat.mul_comm 2 m,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : 3 < m)]
  have hi : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) he'
    (by rw [← hm',hmod,Nat.mod_eq_of_lt (by omega : 8 < m)]; omega)
  have hcol : p ∣ n.choose j := E699B3.dvd_choose_of_digit hp (by omega) he'
    (by rw [← hm',hmod,Nat.mod_eq_of_lt hlarge]; omega)
  exact hbad ⟨p,hp,h8.le,Nat.dvd_gcd hi hcol⟩

theorem block_constraints {D : ℕ} (hD : 0 < D) (w : ℕ → ℕ)
    (hw : ∀ p ∈ (oddThird n).primeFactors, w p * digit n p = D) :
    total (oddThird n) w ≡ D [MOD oddThird n] ∧ D < total (oddThird n) w := by
  have hm : 0 < oddThird n := by unfold oddThird; omega
  have hd (p : ℕ) (hp : p ∈ (oddThird n).primeFactors) : w p * block (oddThird n) p = D := by
    rw [← digit_eq (by omega) hr hp]
    exact hw p hp
  exact ⟨simultaneous hm w D hd,
    weighted_gt (power (oddThird n)) w hd hD (at_least_two hij hj hbad hr)⟩

theorem some_small_power {D : ℕ} (hD : 0 < D) (w : ℕ → ℕ)
    (hw : ∀ p ∈ (oddThird n).primeFactors, w p * digit n p = D) :
    ∃ p ∈ (oddThird n).primeFactors,
      power (oddThird n) p ≤ 2 * (oddThird n).primeFactors.card * w p := by
  have hm : 0 < oddThird n := by unfold oddThird; omega
  obtain ⟨h,hl⟩ := block_constraints hij hj hbad hr hD w hw
  by_contra! hf
  exact impossible h hl (total_lt hm w (power (oddThird n)) hf)

theorem common_multiple {D : ℕ} (hD : 0 < D)
    (hd : ∀ p ∈ (oddThird n).primeFactors, digit n p ∣ D) :
    ∃ p ∈ (oddThird n).primeFactors,
      power (oddThird n) p * digit n p ≤ 2 * (oddThird n).primeFactors.card * D := by
  let w := fun p => D / digit n p
  have hw (p : ℕ) (hp : p ∈ (oddThird n).primeFactors) : w p * digit n p = D :=
    Nat.div_mul_cancel (hd p hp)
  obtain ⟨p,hp,h⟩ := some_small_power hij hj hbad hr hD w hw
  refine ⟨p,hp,?_⟩
  have ht := Nat.mul_le_mul_right (digit n p) h
  rwa [Nat.mul_assoc _ (w p),hw p hp] at ht

end Erdos699.BlockSum
