module

public import Erdos699.EightSoloPrimeShift
import all Erdos699.EightResidualCarry

/-!
# The large-prime part forced into a shifted binomial coefficient

A prime power aligned with x-s moves to the column x-k for every
s < k ≤ 4. Only at distance four can the first level of 11 be lost.
Different labels of x give coprime divisors.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SoloPrime
open Finset Aligned

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

def prefixPart (n x k : ℕ) := ∏ s ∈ range k, part n x s

def cost (k : ℕ) : ℕ := if k = 4 then 11 else 1

private theorem aligned_slot {n x k s p e : ℕ} (hx : 8 < x) (hxn : x ≤ n)
    (hk : k ≤ 4) (hs : s < k) (hp : p.Prime) (he : e ≠ 0)
    (hd : p^e ∣ part n x s) :
    11 ≤ p ∧ ∃ t < 8, p^e ∣ n-t := by
  have h8 := large_only (by omega : s < x) hxn hp ((dvd_pow_self p he).trans hd)
  have h11 : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> revert hp <;> decide
  have hf : p.Coprime (8-s).factorial := hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
  have ha : p^e ∣ (n-s).descFactorial (8-s) := hd.trans (Nat.gcd_dvd_right _ _)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ha
  obtain ⟨u,hu,hd'⟩ := choose_slot (by omega : 0 < 8-s) (by omega : 8-s < n-s)
    hp ((hf.pow_left e).dvd_of_dvd_mul_left ha)
  rw [Nat.sub_sub] at hd'
  exact ⟨h11,s+u,by omega,hd'⟩

private theorem loss {p k : ℕ} (h11 : 11 ≤ p) (hk : k ≤ 4) :
    p^Nat.log p (7+k) ∣ cost k := by
  by_cases h : 7+k < p
  · rw [Nat.log_of_lt h, pow_zero]
    exact one_dvd _
  rw [show p = 11 by omega,show k = 4 by omega]
  decide +kernel

private theorem column_carries {n x k s p e t : ℕ} (hx : 8 < x) (hxn : x ≤ n)
    (hs : s < k) (hk : k ≤ x) (hp : p.Prime)
    (ht : t < 8) (hd : p^e ∣ n-t) (hdx : p^e ∣ x-s) :
    p^(e-Nat.log p (7+k)) ∣ n.choose (x-k) := by
  apply Residual.band_dvd hp (by omega)
  intro r hr he
  have hq := (Nat.lt_pow_succ_log_self hp.one_lt (7+k)).trans_le
    (Nat.pow_le_pow_right hp.pos hr)
  have hrn : n % p^r = t := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr ((pow_dvd_pow _ he).trans hd)).symm
    (Nat.mod_eq_of_lt (by omega))
  have hrx : x % p^r = s := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : s ≤ x)).mpr ((pow_dvd_pow _ he).trans hdx)).symm
    (Nat.mod_eq_of_lt (by omega))
  by_contra! h
  have hsum := Nat.add_mod (x-k) k (p^r)
  rw [Nat.sub_add_cancel (by omega : k ≤ x), Nat.mod_eq_of_lt (by omega : k < p^r),
    Nat.mod_eq_of_lt (by omega : (x-k)%p^r + k < p^r)] at hsum
  exact hs.not_ge (by rw [← hrx,hsum]; exact Nat.le_add_left _ _)

theorem part_to_eight {n x k s : ℕ} (hx : 8 < x) (hxn : x ≤ n)
    (hk : k ≤ 4) (hs : s < k) :
    part n x s ∣ n.choose 8 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨h11,t,ht,hdn⟩ := aligned_slot hx hxn hk hs hp he hd
  have h8 : p^e ∣ n.choose 8 := by
    have h := Residual.band_dvd (b:=0) (d:=e) hp (by omega : 8 ≤ n)
    rw [Nat.sub_zero] at h
    apply h
    intro r hr he'
    have hq := h11.trans (Nat.le_self_pow hr.ne' p)
    have hrn : n % p^r = t := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr ((pow_dvd_pow _ he').trans hdn)).symm
      (Nat.mod_eq_of_lt (by omega))
    rwa [hrn,Nat.mod_eq_of_lt (by omega : 8 < p^r)]
  exact h8

theorem part_to_shift {n x k s m L : ℕ} (hx : 8 < x) (hxn : x ≤ n)
    (hk : k ≤ 4) (hs : s < k) (hkm : k ≤ m) (hmx : m ≤ x)
    (hL : ∀ p : ℕ, p.Prime → 11 ≤ p → p^Nat.log p (7+m) ∣ L) :
    part n x s ∣ L * G n (x-m) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨h11,t,ht,hdn⟩ := aligned_slot hx hxn hk hs hp he hd
  have h8 := hd.trans (part_to_eight hx hxn hk hs)
  have hcol := column_carries hx hxn (hs.trans_le hkm) hmx hp ht hdn (hd.trans (part_dvd _ _ _))
  have hg : p^(e-Nat.log p (7+m)) ∣ G n (x-m) :=
    Nat.dvd_gcd ((pow_dvd_pow p (Nat.sub_le _ _)).trans h8) hcol
  apply dvd_trans _ (Nat.mul_dvd_mul (hL p hp h11) hg)
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem prefix_of_parts {n x k Z : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hk : k ≤ 4)
    (hd : ∀ s < k, part n x s ∣ Z) :
    prefixPart n x k ∣ Z := by
  suffices H : ∀ r ≤ k, prefixPart n x r ∣ Z from H k le_rfl
  intro r
  induction r with
  | zero => simp [prefixPart]
  | succ r ih =>
    intro hr
    rw [prefixPart,prod_range_succ]
    have hc : (∏ s ∈ range r, part n x s).Coprime (part n x r) := by
      apply Nat.Coprime.prod_left
      intro s hs
      have hsr := mem_range.mp hs
      apply Nat.coprime_of_dvd
      intro p hp ha hb
      have h8 := large_only (by omega : s < x) hxn hp ha
      have h := Nat.dvd_sub (ha.trans (part_dvd _ _ _)) (hb.trans (part_dvd _ _ _))
      have := Nat.le_of_dvd (by omega) h
      omega
    exact hc.mul_dvd_of_dvd_of_dvd (ih (by omega)) (hd r hr)

theorem prefix_to_eight {n x k : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hk : k ≤ 4) :
    prefixPart n x k ∣ n.choose 8 :=
  prefix_of_parts hx hxn hk fun _ hs => part_to_eight hx hxn hk hs

theorem prefix_to_column {n x k : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hk : k ≤ 4) :
    prefixPart n x k ∣ cost k * G n (x-k) :=
  prefix_of_parts hx hxn hk fun _ hs =>
    part_to_shift hx hxn hk hs le_rfl (by omega) (fun _ _ h11 => loss h11 hk)

theorem prefix_coprime {n j x k : ℕ} (hx : 8 < x) (hxn : x ≤ n) (hk : k ≤ 4)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ G n j) :
    (prefixPart n x k).Coprime (G n j) := by
  apply Nat.Coprime.prod_left
  intro s hs
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  exact hbad ⟨p,hp,large_only (by have := mem_range.mp hs; omega : s < x) hxn hp ha,hb⟩

end Erdos699.Peaks.Eight.SoloPrime
