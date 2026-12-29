module

public import Erdos699.EightLabels5102
public import Erdos699.Eight025ColumnLimits
import all Erdos699.EightResidualCarry

/-!
# A common divisor retained by opposite shifts

For two different shift directions a large prime power cannot be lost
from both binomial coefficients. The two denominators have factors
whose sum would be n plus an integer between 2 and 8. A prime power
also dividing the eighth coefficient then divides an integer in [2,15].
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SoloPrime
open Slots Finset Aligned

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

def G (n x : ℕ) := Nat.gcd (n.choose 8) (n.choose x)

theorem choose_slot {n i p e : ℕ} (hi : 0 < i) (hi' : i < n) (hp : p.Prime)
    (hd : p^e ∣ n.choose i) : ∃ t < i, p^e ∣ n-t := by
  obtain ⟨t,ht,hd'⟩ := locate hi n p
  have he := ((hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hi'.le)).mp hd).trans
    (short_valuation hi' hp)
  exact ⟨t,ht,(pow_dvd_pow _ he).trans hd'⟩

private theorem shift_identity {n x k : ℕ} (hk : k ≤ x) (hx : x ≤ n) :
    n.choose x * x.choose k = n.choose (x-k) * (n-x+k).choose k := by
  rw [← Nat.choose_symm hk, Nat.choose_mul (Nat.sub_le _ _),
    show x-(x-k) = k by omega, show n-(x-k) = n-x+k by omega]

private theorem retain {n x k e p : ℕ} (hp : p.Prime) (hk : k ≤ x) (hx : x < n)
    (hd : p^e ∣ G n x) (hu : ¬p^(Nat.log p 15 + 1) ∣ (n-x+k).choose k) :
    p^e ∣ 360360 * G n (x-k) := by
  let b := Nat.log p 15
  have ha : p^b ∣ 360360 := by
    have h : ∀ u ∈ range 16, 0 < u → u ∣ 360360 := by decide +kernel
    exact h _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.pow_log_le_self p (by decide))))
      (pow_pos hp.pos _)
  have hn : (n-x+k).choose k ≠ 0 := Nat.choose_ne_zero (by omega)
  have hb : ((n-x+k).choose k).factorization p ≤ b :=
    Nat.le_of_not_gt fun h => hu ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have h0 : n.choose (x-k) ≠ 0 := Nat.choose_ne_zero (by omega)
  have h := dvd_mul_of_dvd_left (hd.trans (Nat.gcd_dvd_right _ _)) (x.choose k)
  rw [shift_identity hk hx.le] at h
  have hm := (hp.pow_dvd_iff_le_factorization (mul_ne_zero h0 hn)).mp h
  rw [Nat.factorization_mul h0 hn, add_apply] at hm
  have hg : p^(e-b) ∣ G n (x-k) := Nat.dvd_gcd
    ((pow_dvd_pow _ (Nat.sub_le e b)).trans (hd.trans (Nat.gcd_dvd_left _ _)))
    ((hp.pow_dvd_iff_le_factorization h0).mpr (by omega))
  apply dvd_trans _ (Nat.mul_dvd_mul ha hg)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem opposite_lcm {n j k l : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hk : 0 < k) (hk' : k ≤ 4) (hl : 0 < l) (hl' : l ≤ 4) :
    G n j ∣ 360360 * Nat.lcm (G n (j-k)) (G n (j+l)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  let r := Nat.log p 15 + 1
  by_cases h : p^r ∣ (n-j+k).choose k
  · have hs : G n (n-j) = G n j := by rw [G,G,Nat.choose_symm (by omega : j ≤ n)]
    have hs' : G n (n-j-l) = G n (j+l) := by
      rw [G,G,Nat.sub_sub,Nat.choose_symm (by omega : j+l ≤ n)]
    by_cases he : e < r
    · have h15 := (Nat.pow_le_pow_right hp.pos (show e ≤ Nat.log p 15 by unfold r at he; omega)).trans
        (Nat.pow_log_le_self _ (by decide : 15 ≠ 0))
      have hd' : ∀ u ∈ range 16, 0 < u → u ∣ 360360 := by decide +kernel
      exact dvd_mul_of_dvd_left (hd' _ (mem_range.mpr (by omega)) (pow_pos hp.pos _)) _
    have hright : ¬ p^r ∣ (n-(n-j)+l).choose l := by
      intro h'
      obtain ⟨t,ht,hd₀⟩ := choose_slot (by decide : 0 < 8) (by omega) hp
        ((pow_dvd_pow _ (le_of_not_gt he)).trans (hd.trans (Nat.gcd_dvd_left _ _)))
      obtain ⟨u,hu,h₁⟩ := choose_slot hk (by omega) hp h
      obtain ⟨v,hv,h₂⟩ := choose_slot hl (by omega) hp h'
      have hf := Nat.dvd_sub (dvd_add h₁ h₂) hd₀
      have hle := Nat.le_of_dvd (by omega) hf
      have hbig : 15 < p^r := Nat.lt_pow_succ_log_self hp.one_lt _
      omega
    have hstep := retain hp (by omega : l ≤ n-j) (by omega)
      (show p^e ∣ G n (n-j) by rwa [hs]) hright
    rw [hs'] at hstep
    exact hstep.trans (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _))
  exact (retain hp (by omega : k ≤ j) (by omega) hd h).trans
    (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _))

end Erdos699.Peaks.Eight.SoloPrime
