module

public import Erdos699.EightPascalTerminal
public import Erdos699.EightLiftDigit

/-! # A digit restriction on the third free offset

For each full prime power q of (n-3)/2, the congruence n = q+3
modulo q² forces q into the two central axis remainders. Keep the
product of the prime powers for which the congruence fails. Together
with the central remainders they must cover the whole odd part.
-/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks Peaks.Slots Peaks.Eight Peaks.Eight.Residual
set_option Elab.async false
set_option maxHeartbeats 2700000

def oddThird (n : ℕ) := (n-3)/2

def missingThird (n : ℕ) :=
  ∏ p ∈ (oddThird n).primeFactors, let q := p^((oddThird n).factorization p)
    if n % (q*q) = q+3 then 1 else q

theorem oddThird_large {n p : ℕ} (hr : residues n 3 = ⟨5,1,0,2⟩)
    (hp : p.Prime) (hd : p ∣ oddThird n) : 8 < p := by
  by_contra! h
  have hs : ∀ q ∈ range 9, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by decide +kernel
  unfold oddThird at hd
  have hn : n%8 = 5 := congrArg (fun q => q.a) hr
  rcases hs p (mem_range.mpr (Nat.lt_succ_of_le h)) hp with rfl|rfl|rfl|rfl
  · clear * - hn hd
    omega
  · have h3 : n%27 = 1 := congrArg (fun q => q.b) hr
    omega
  · have h5 : n%125 = 0 := congrArg (fun q => q.c) hr
    omega
  have h7 : n%343 = 2 := congrArg (fun q => q.d) hr
  omega

theorem oddThird_coprime {n : ℕ} (hr : residues n 3 = ⟨5,1,0,2⟩) (j : ℕ) :
    Nat.Coprime (oddThird n) (720 * sharedMass n j) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hs
  have ht := oddThird_large hr hp hd
  rcases hp.dvd_mul.mp hs with h|h
  · have := hp.dvd_factorial.mp (show p ∣ Nat.factorial 6 from h)
    omega
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have := Nat.le_of_dvd (mem_filter.mp hq).2.pos (hp.dvd_of_dvd_pow hpq)
  have := mem_range.mp (mem_filter.mp hq).1
  omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad

theorem digit_rest {p e : ℕ} (hp : p.Prime) (hp8 : 8 < p) (he : 0 < e)
    (hd : n % (p^e * p^e) = p^e + 3) : p^e ∣ rest8 n j 4 := by
  rw [← pow_add] at hd
  obtain ⟨x,s,hx,hs,hxs⟩ := LiftDigit.one_side hij hj hbad hp hp8 (by decide : 3 < 8) he he hd
  have hd' := LiftDigit.excess (by omega : 8 < x) (by omega : x ≤ n) hp hp8
    (by decide : 3 < 8) he he hd (by omega : s < 4) hxs
  have hc : p^e ∣ axisRest n x 4 := hd'.trans
    (dvd_prod_of_mem (fun u => (x-u)/Aligned.part n x u) (mem_range.mpr (by omega : s < 4)))
  rcases hx with rfl|rfl
  · exact dvd_mul_of_dvd_left hc _
  exact dvd_mul_of_dvd_right hc _

include hr

theorem digit_cover : oddThird n ∣ missingThird n * rest8 n j 4 := by
  have hpos : oddThird n ≠ 0 := by unfold oddThird; omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp he
  by_cases hz : e = 0
  · simp [hz]
  have hd := (dvd_pow_self p hz).trans he
  have ht := (hp.pow_dvd_iff_le_factorization hpos).mp he
  refine (pow_dvd_pow p ht).trans ?_
  by_cases h : n % (p^((oddThird n).factorization p) * p^((oddThird n).factorization p)) =
      p^((oddThird n).factorization p) + 3
  · exact dvd_mul_of_dvd_right (digit_rest hij hj hbad hp (oddThird_large hr hp hd)
      ((Nat.pos_of_ne_zero hz).trans_le ht) h) _
  apply dvd_mul_of_dvd_left
  unfold missingThird
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hpos⟩
  exact dvd_trans (by simpa only [ite_eq_right h] using dvd_refl (p^((oddThird n).factorization p)))
    (dvd_prod_of_mem (fun s => let q := s^((oddThird n).factorization s)
      if n % (q*q) = q+3 then 1 else q) hm)

theorem digit_center : oddThird n * (720 * sharedMass n j) ∣
    missingThird n * binaryLoss j * rest8 n j 4 := by
  apply (oddThird_coprime hr j).mul_dvd_of_dvd_of_dvd
  · rw [Nat.mul_comm (missingThird n), Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (digit_cover hij hj hbad hr) _
  rw [Nat.mul_assoc]
  exact dvd_mul_of_dvd_right (terminal_sandwich hij hj hbad hr (by decide : 4 ≤ 8)).1 _

end Erdos699.PascalBlock
