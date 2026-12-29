module

public import Erdos699.EightSupport5102
public import Erdos699.EightTwistGrid

/-!
# Different row residues at the first three labels on both sides

The aligned factors at labels 0, 1 and 2 exceed the bound for any single
grid point. Thus two different row entries contribute to each such label.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord5102
open Aligned Finset Nine FlatThree.P87

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

def floorAt (s : ℕ) : ℕ := [893114,856115,779941,584333].getD s 0

private theorem axis_one_term {n x s : ℕ} (hx : 8 ≤ x) (hxn : x ≤ n) (hs : s < 4) :
    axisPart n x axis ≤ part n x s ^ axis s * n^(87-axis s) := by
  have hs' : s ∈ range 8 := mem_range.mpr (by omega)
  have hsum : ∑ u ∈ (range 8).erase s, axis u = 87 - axis s := by
    have ht : ∑ u ∈ range 8, axis u = 87 := by decide +kernel
    rw [← add_sum_erase _ _ hs'] at ht
    omega
  rw [axisPart, ← mul_prod_erase _ _ hs', ← hsum, ← prod_pow_eq_pow_sum]
  apply Nat.mul_le_mul_left
  apply prod_le_prod
  intro u hu
  have ht := mem_range.mp (mem_of_mem_erase hu)
  exact Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < x-u) (part_dvd n x u)).trans
    (by omega)) _

theorem label_large {n j x s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hx : x = j ∨ x = n-j) (hs : s < 4) :
    n^(floorAt s) < part n x s ^ 1000000 := by
  have h := one_side hij hj hbad hr hx
  have hcap : floorAt s * axis s + (87-axis s)*1000000 ≤ 83259000 := by
    interval_cases s <;> decide +kernel
  by_contra! hsmall
  apply h.not_ge
  apply (Nat.pow_le_pow_left (axis_one_term (n:=n) (x:=x) (by omega) (by omega) hs) _).trans
  rw [mul_pow, ← pow_mul, Nat.mul_comm (axis s), pow_mul]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall (axis s))).trans
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) hcap

private theorem part_away {n x s t : ℕ} (hx : 8 ≤ x) (hxn : x ≤ n) (hs : s < 8)
    (ht : s ≤ t) (ht' : t < 8)
    (h : ∀ p : ℕ, p.Prime → p ∣ part n x s → n % p = t) :
    part n x s ∣ n-t := by
  have hd : part n x s ∣ (n-s).descFactorial (8-s) := Nat.gcd_dvd_right _ _
  rw [Nat.descFactorial_eq_prod_range, ← mul_prod_erase _ _ (mem_range.mpr
    (by omega : t-s < 8-s)), show n-s-(t-s) = n-t by omega] at hd
  have hc : (part n x s).Coprime (∏ u ∈ (range (8-s)).erase (t-s), (n-s-u)) := by
    apply Nat.Coprime.prod_right
    intro u hu
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    have hu' := mem_range.mp hu
    apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    have h8 := large_only (by omega : s < x) hxn hp hp1
    have he := h p hp hp1
    rw [Nat.sub_sub] at hp2
    have hr : n % p = s+u :=
      Eq.trans ((Nat.modEq_iff_dvd' (by omega : s+u ≤ n)).mpr hp2).symm
        (Nat.mod_eq_of_lt (by omega))
    omega
  exact hc.dvd_of_dvd_mul_right hd

theorem label_other {n j x s t : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hx : x = j ∨ x = n-j) (hs : s < 3)
    (ht : s ≤ t) (ht' : t < 8) :
    ∃ p : ℕ, p.Prime ∧ p ∣ part n x s ∧ n % p ≠ t := by
  by_contra! h
  have hdt := part_away (by omega : 8 ≤ x) (by omega : x ≤ n) (by omega : s < 8) ht ht' h
  have hl := label_large hij hj hbad hr hx (by omega : s < 4)
  have hf : 769800 ≤ floorAt s := by interval_cases s <;> decide +kernel
  apply ((Nat.pow_le_pow_right (by omega : 0 < n) hf).trans_lt hl).not_ge
  have hdx := part_dvd n x s
  rcases hx with rfl|rfl
  · exact (slot_divisor_lt hij hj hbad ht' ht hdt hdx).le
  have hds : part n (n-j) s ∣ j-(t-s) := by
    rw [show j-(t-s) = (n-t)-(n-j-s) by omega]
    exact Nat.dvd_sub hdt hdx
  exact (slot_divisor_lt hij hj hbad ht' (Nat.sub_le t s) hdt hds).le

theorem label_residue {n x s p : ℕ} (hx : 8 ≤ x) (hxn : x ≤ n) (hs : s < 8)
    (hp : p.Prime) (hd : p ∣ part n x s) :
    8 ≤ p ∧ p ∣ x-s ∧ s ≤ n % p ∧ n % p < 8 := by
  have h8 := large_only (by omega : s < x) hxn hp hd
  have hpd : p ∣ (n-s).descFactorial (8-s) := hd.trans (Nat.gcd_dvd_right _ _)
  rw [Nat.descFactorial_eq_prod_range] at hpd
  obtain ⟨u,hu,hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
  have hu' := mem_range.mp hu
  rw [Nat.sub_sub] at hd'
  have hr : n % p = s+u :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : s+u ≤ n)).mpr hd').symm
      (Nat.mod_eq_of_lt (by omega))
  exact ⟨h8, hd.trans (part_dvd n x s), by omega, by omega⟩

theorem two_labels {n j x s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hx : x = j ∨ x = n-j) (hs : s < 3) :
    ∃ p q : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ x-s ∧ q.Prime ∧ 8 ≤ q ∧ q ∣ x-s ∧
      s ≤ n % p ∧ n % p < 8 ∧ s ≤ n % q ∧ n % q < 8 ∧ n % p ≠ n % q := by
  obtain ⟨p,hp,hd,_⟩ := label_other hij hj hbad hr hx hs le_rfl (by omega)
  have hrp := label_residue (by omega : 8 ≤ x) (by omega) (by omega : s < 8) hp hd
  obtain ⟨q,hq,he,hne⟩ := label_other hij hj hbad hr hx hs hrp.2.2.1 hrp.2.2.2
  have hrq := label_residue (by omega : 8 ≤ x) (by omega) (by omega : s < 8) hq he
  exact ⟨p,q,hp,hrp.1,hrp.2.1,hq,hrq.1,hrq.2.1,hrp.2.2.1,hrp.2.2.2,
    hrq.2.2.1,hrq.2.2.2,hne.symm⟩

end Erdos699.Peaks.Eight.Ord5102
