module

public import Erdos699.EightShiftMass2110
import all Erdos699.EightShiftMass

/-!
# Endpoint primes from offsets three through seven in the repeated placement

The factors n-1 and n-2 already appear in the upper bound on the shifted
gcd. They can pay for their large primes as well as their small primes.
Consequently only the last five offsets are needed in the residual product.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

/-- The part of the shifted mass coming from offsets 3 through 7. -/
def farShiftMass (n x : ℕ) : ℕ :=
  let d := shiftMass n x
  ∏ p ∈ d.primeFactors.filter (fun p => 3 ≤ n % p ∧ n % p < 8), p ^ d.factorization p

private theorem shift_large {n x p : ℕ} (hp : p.Prime) (hd : p ∣ shiftMass n x) : 8 ≤ p := by
  unfold shiftMass at hd
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hm,h8,_⟩ := mem_filter.mp hq
  have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hm)).mp
    (hp.dvd_of_dvd_pow hpq)
  exact he.symm ▸ h8

private theorem far_factor {n x p e : ℕ} (hn : 9 ≤ n) (hp : p.Prime) (he : 0 < e)
    (ha : p^e ∣ (n-1).choose 7) (hd : p^e ∣ (n-1)*(n-2)*shiftMass n x) :
    p^e ∣ (n-1)*(n-2)*farShiftMass n x := by
  by_cases hab : p^e ∣ (n-1)*(n-2)
  · exact dvd_mul_of_dvd_left hab _
  have hpm : p ∣ shiftMass n x := by
    by_contra h
    exact hab (((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right hd)
  have hp8 := shift_large hp hpm
  obtain ⟨t,ht,hdt⟩ := shifted_slot hn hp ha
  have ht2 : 2 ≤ t := by
    by_contra! h
    apply hab
    rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl
    · exact dvd_mul_of_dvd_left hdt _
    · exact dvd_mul_of_dvd_right (by simpa only [Nat.sub_sub] using hdt) _
  rw [Nat.sub_sub] at hdt
  have hmod {a : ℕ} (ha : a < 8) (h : p ∣ n-a) : n % p = a :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : a ≤ n)).mpr h).symm (Nat.mod_eq_of_lt (by omega))
  have hr := hmod (by omega : 1+t < 8) ((dvd_pow_self p he.ne').trans hdt)
  have hnc : ¬p ∣ (n-1)*(n-2) := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := hmod (by decide : 1 < 8) h
      omega
    · have := hmod (by decide : 2 < 8) h
      omega
  have hpow := ((hp.coprime_iff_not_dvd.mpr hnc).pow_left e).dvd_of_dvd_mul_left hd
  have hm0 := (Nat.pos_of_dvd_of_pos (shiftMass_dvd (x:=x) (by omega : 8 ≤ n))
    (Nat.gcd_pos_of_pos_left x (Nat.choose_pos (by omega : 7 ≤ n-1)))).ne'
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hpm,hm0⟩
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm0).mp hpow)).trans
    (dvd_prod_of_mem (fun q => q ^ (shiftMass n x).factorization q)
      (mem_filter.mpr ⟨hm,by omega,by omega⟩))

theorem farShiftMass_dvd {n x : ℕ} (hn : 8 ≤ n) : farShiftMass n x ∣ shiftMass n x := by
  have hm0 := (Nat.pos_of_dvd_of_pos (shiftMass_dvd (x:=x) hn)
    (Nat.gcd_pos_of_pos_left x (Nat.choose_pos (by omega : 7 ≤ n-1)))).ne'
  exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p ^ (shiftMass n x).factorization p)
    (filter_subset (fun p => 3 ≤ n % p ∧ n % p < 8) (shiftMass n x).primeFactors))
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm0).symm)

private theorem far_lower_power {n a b : ℕ} (hab : a ≤ b) (hb : 2^b ≤ n) : 2^a ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hab).trans hb

theorem repeated_far_mass {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) :
    n < 2^105 * (farShiftMass n j)^11 ∧ n < 2^105 * (farShiftMass n (n-j))^11 := by
  have h := repeated_residues hij hj hbad hr le_rfl (by decide)
  have hn : 257 ≤ n := le_trans (by decide : 257 ≤ 2^9)
    (far_lower_power (by decide : 9 ≤ 100000000) (large hij hj hbad))
  have h2 : n % 8 = 2 := congrArg Quad.a h
  have h3 : n % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (by decide : 9 ∣ 3^3), show n % 3^3 = 1 from congrArg Quad.b h]
  have h5 : n % 25 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (by decide : 25 ∣ 5^3), show n % 5^3 = 1 from congrArg Quad.c h]
  have h7 : 49 ∣ n := dvd_trans (by decide : 49 ∣ 7^3) (Nat.dvd_of_mod_eq_zero (congrArg Quad.d h))
  have shift (k x : ℕ) (hk : 7 < k) (hkn : k ≤ (n-1)/2)
      (he : n * (n-1).choose k = n.choose j * x) :
      n < 2^105 * (farShiftMass n x)^11 := by
    have hd := shifted_gcd_dvd (by omega) hbad h2 h3 h5 h7 he
    clear h2 h3 h5 h7
    apply shifted_growth hn hk hkn
    · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro p e hp hpw
      by_cases he0 : e = 0
      · simp [he0]
      exact far_factor (by omega) hp (Nat.pos_of_ne_zero he0)
        (hpw.trans (Nat.gcd_dvd_left _ _)) (hpw.trans hd)
    · exact Nat.pos_of_dvd_of_pos ((farShiftMass_dvd (by omega : 8 ≤ n)).trans
        (shiftMass_dvd (by omega))) (Nat.gcd_pos_of_pos_left x (Nat.choose_pos (by omega)))
  clear h2 h3 h5 h7
  have hleft := shift (j-1) j (by omega) (by omega) (by
    have he := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rwa [show n-1+1 = n by omega, show j-1+1 = j by omega] at he)
  refine ⟨hleft, ?_⟩
  by_cases h : n = 2*j
  · rw [show n-j = j by omega]
    exact hleft
  apply shift j (n-j) (by omega) (by omega)
  have he := Nat.choose_mul_succ_eq (n-1) j
  rwa [show n-1+1 = n by omega, Nat.mul_comm ((n-1).choose j)] at he

theorem repeated_far_prime {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : hasCollision (residues n 3)) (hx : x = j ∨ x = n-j) :
    ∃ p s : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ x ∧ 3 ≤ s ∧ s < 8 ∧ p ∣ n-s := by
  have hmass : n < 2^105 * (farShiftMass n x)^11 := by
    obtain ⟨h₁,h₂⟩ := repeated_far_mass hij hj hbad hr
    rcases hx with rfl|rfl <;> assumption
  have hc : farShiftMass n x ≠ 1 := by
    intro h
    rw [h,one_pow,mul_one] at hmass
    exact hmass.not_ge (far_lower_power (by decide : 105 ≤ 100000000) (large hij hj hbad))
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hc
  unfold farShiftMass at hpd
  obtain ⟨q,hq,-⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
  obtain ⟨hm,h3,h8⟩ := mem_filter.mp hq
  obtain ⟨hqp,hqm,_⟩ := Nat.mem_primeFactors.mp hm
  have hqx := hqm.trans ((shiftMass_dvd (by omega : 8 ≤ n)).trans (Nat.gcd_dvd_right _ _))
  exact ⟨q,n%q,hqp,shift_large hqp hqm,hqx,h3,h8,Nat.dvd_sub_mod n⟩

end Erdos699.Peaks.Eight
