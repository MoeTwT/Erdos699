module

public import Erdos699.EightLineCover
import all Erdos699.EightPairMass
import all Erdos699.EightGridSupport
import all Erdos699.EightKrawtchoukSize

/-!
# How much prime-power mass a line cover can miss

The peak exponent 2.928088 leaves more than 0.071910 beyond five line
factors. Count the entire prime power of every prime whose mark receives
fewer than m incidences. Their product must exceed n^(71910/1000000).
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LineCover
open Finset Slots PairMass

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}

private theorem choose_mass (hn : 8 < n) :
    n.choose 8 ∣ mass n 8 * ∏ p ∈ primes n, top n 8 p := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  have he := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hn.le)).mp hd
  have htop : p^e ∣ top n 8 p := pow_dvd_pow _ (he.trans (short_valuation hn hp))
  by_cases he0 : e = 0
  · simp [he0]
  rcases lt_or_ge p 8 with h|h
  · exact dvd_mul_of_dvd_left (htop.trans (top_dvd_mass (mem_filter.mpr ⟨mem_range.mpr h,hp⟩))) _
  have hm : p ∈ primes n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self p he0).trans hd,Nat.choose_ne_zero hn.le⟩,h⟩
  exact dvd_mul_of_dvd_right (htop.trans (dvd_prod_of_mem (top n 8) hm)) _

private theorem scaled_gap {M T : ℕ} (hn : 1 < n) (hs : (2^44)^1000000 ≤ n)
    (hM : M^1000000 ≤ n^71910) (hu : T^1000000 ≤ n^2928088)
    (hl : n^8 ≤ 2^44*M*T*n^5) : False := by
  have hc : (2^44*M)^1000000 ≤ n^71911 := by
    rw [mul_pow, show 71911 = 1+71910 by decide, pow_add, pow_one]
    exact Nat.mul_le_mul hs hM
  have hf := Nat.pow_le_pow_left hl 1000000
  rw [mul_pow, mul_pow] at hf
  have hle := hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hu))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at hle
  exact (Nat.pow_lt_pow_right hn (by decide : 71911+2928088+5*1000000 < 8*1000000)).not_ge hle

theorem high_with (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {M : ℕ} (hM : M^1000000 ≤ n^71910) :
    M*(16*n)^5 < ∏ p ∈ primes n, top n 8 p := by
  have hT : 0 < ∏ p ∈ primes n, top n 8 p :=
    prod_pos fun p hp => pow_pos (PairMass.mem hp).1.pos _
  have h8 : n^8 ≤ 2^24 * n.choose 8 := calc
    _ ≤ (2*(n+1-8))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2^8 * (8:ℕ).factorial) * n.choose 8 := by
      rw [mul_pow, mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n 8)
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hn14 : 14 ≤ n := by omega
  have hn8 : 8 < n := by omega
  have hn2 : 1 < n := by omega
  have hn := large hij hj hbad
  have hu := Krawtchouk.peak_total hn hn14
  change (mass n 8)^1000000 ≤ n^2928088 at hu
  have hpow := PairMass.scale (by decide : 0 < 2) hn
  by_contra! h
  apply scaled_gap hn2 hpow hM hu
  refine (h8.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.mul_pos (mass_pos n 8) hT) (choose_mass hn8)))).trans ?_
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans_eq
  rw [mul_pow, show (2:ℕ)^44 = 2^24 * 16^5 by decide]
  exact (show ∀ a b c d e : ℕ, a*(b*(c*(d*e))) = a*d*c*b*e by intros; ring) _ _ _ _ _

def missed (n j m : ℕ) (L : List Line) : Finset ℕ :=
  (primes n).filter fun p => L.countP (hit (n%p) (j%p)) < m

def loss (n j m : ℕ) (L : List Line) : ℕ :=
  ∏ p ∈ missed n j m L, top n 8 p

/-- Even the partially covered marks are charged in full to the loss. -/
theorem loss_lower (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {m : ℕ} {L : List Line} (hm : 0 < m) (hlen : L.length ≤ 5*m)
    (hl : ∀ l ∈ L, valid l) : n^71910 < (loss n j m L)^1000000 := by
  by_contra! h
  have hi := (incidence_bound hij hj hbad hl).trans
    (Nat.pow_le_pow_right (by omega : 0 < 16*n) hlen)
  rw [pow_mul] at hi
  apply (Nat.pow_lt_pow_left (high_with hij hj hbad h) hm.ne').not_ge
  rw [mul_pow]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hi)
  rw [loss, missed, prod_filter, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  have hpos : 0 < top n 8 p := pow_pos (PairMass.mem hp).1.pos _
  split
  · exact Nat.le_mul_of_pos_right _ (pow_pos hpos _)
  · rw [one_pow, one_mul]
    exact Nat.pow_le_pow_right hpos (by omega)

theorem impossible_loss (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {m b : ℕ} {L : List Line} (hm : 0 < m) (hlen : L.length ≤ 5*m)
    (hl : ∀ l ∈ L, valid l) (hb : b ≤ 7191000) (hM : loss n j m L ≤ 2^b) : False := by
  exact (loss_lower hij hj hbad hm hlen hl).not_ge
    (GridSupport.scale_bound (by decide : 0 < 2) hM (large hij hj hbad)
      (by omega : b*1000000 ≤ 100000000*71910))

end Erdos699.Peaks.Eight.LineCover
