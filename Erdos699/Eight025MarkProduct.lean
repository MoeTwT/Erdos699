module

public import Erdos699.EightGridMarks
public import Erdos699.EightResidualSlots

/-!
# Paying for a row using only the labels that occur

Every large prime power dividing a row selects the same residue as
the underlying prime. Consequently the product can be taken over
actual marks, even on an occupied row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots Residual

set_option Elab.async false
set_option maxHeartbeats 900000

theorem mark_le {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hs : s ∈ marks n j t) : s ≤ t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,h8⟩ := mem_filter.mp hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hpr (by decide))
  have hm : n % p = t := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  by_contra! h
  have h8d : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit (e:=1) hpr
    (by omega) (by decide) (by rw [pow_one,hm,Nat.mod_eq_of_lt hp8]; exact ht)
  exact hbad ⟨p,hpr,h8,Nat.dvd_gcd h8d (E699B3.dvd_choose_of_digit (e:=1)
    hpr (by omega) (by decide) (by rw [pow_one,hm]; exact h))⟩

theorem marks_product_dvd {n j t P : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (hp : ∀ p ∈ indices 8, slot n p = t → top n 8 p ∣ P) :
    n-t ∣ 420*P*∏ s ∈ marks n j t, Nat.gcd (n-t) (j-s) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hpr hd
  by_cases he : e = 0
  · simp [he]
  have hpow : p^e ∣ top n 8 p := pow_dvd_pow _
    (((hpr.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd).trans
      (le_sup (f:=fun r => (n-r).factorization p) (mem_range.mpr ht)))
  by_cases hsmall : p^e < 8
  · have hf : ∀ k ∈ range 8, 0 < k → k ∣ 420 := by decide +kernel
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (hf _ (mem_range.mpr hsmall) (pow_pos hpr.pos e)) _) _
  have hm : n % p^e = t := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm (Nat.mod_eq_of_lt (by omega))
  rcases lt_or_ge p 8 with h8|h8
  · have hi : p ∈ indices 8 := mem_filter.mpr ⟨mem_range.mpr h8,hpr⟩
    have hs := slot_lt n p
    have hm' : n % p^e = slot n p := Eq.trans
      ((Nat.modEq_iff_dvd' (by omega : slot n p ≤ n)).mpr (hpow.trans (slot_dvd n p))).symm
      (Nat.mod_eq_of_lt (by omega))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (hpow.trans (hp p hi (hm'.symm.trans hm))) _) _
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hpr (by decide))
  have hpe := hp8.trans_le (Nat.le_self_pow he p)
  have hsj : j % p^e ≤ t := by
    by_contra! h
    have h8d : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hpr (by omega) (Nat.pos_of_ne_zero he)
      (by rw [hm,Nat.mod_eq_of_lt hpe]; exact ht)
    exact hbad ⟨p,hpr,h8,Nat.dvd_gcd h8d (E699B3.dvd_choose_of_digit hpr
      (by omega) (Nat.pos_of_ne_zero he) (hm.trans_lt h))⟩
  have hmem : j % p^e ∈ marks n j t := by
    apply mem_image.mpr
    refine ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpr,(dvd_pow_self p he).trans hd,by omega⟩,h8⟩,?_⟩
    rw [← Nat.mod_mod_of_dvd j (dvd_pow_self p he),
      Nat.mod_eq_of_lt (by omega : j % p^e < p)]
  exact dvd_mul_of_dvd_right ((Nat.dvd_gcd hd (Nat.dvd_sub_mod j)).trans
    (dvd_prod_of_mem (fun s => Nat.gcd (n-t) (j-s)) hmem)) _

end Erdos699.Peaks.Eight.Quartic025
