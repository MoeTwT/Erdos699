module

public import Erdos699.EightGridSupport
public import Erdos699.EightSpacing

/-! # Exact products over all positions of a row

Split n-t as A*d with A supported on primes at least eight and d supported
on smaller primes. For a failure in column eight every prime power in A
appears in exactly one grid gcd. No mark threshold is used.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.RowProduct
open Finset

set_option Elab.async false
set_option maxHeartbeats 2400000

def mass (m j t : ℕ) := ∏ s ∈ range (t+1), Nat.gcd m (j-s)

def full (n j t : ℕ) := mass (n-t) j t

private theorem split_gcd {a b : ℕ} (hc : Nat.Coprime a b) (x : ℕ) :
    Nat.gcd (a*b) x = Nat.gcd a x * Nat.gcd b x := by
  have eq (u : ℕ) (hu : u ∣ a*b) :
      Nat.gcd (Nat.gcd (a*b) x) u = Nat.gcd u x := by
    rw [Nat.gcd_comm _ u, ← Nat.gcd_assoc, Nat.gcd_eq_left hu]
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (Nat.gcd_dvd_left (a*b) x)
  rw [eq a (dvd_mul_right _ _), eq b (dvd_mul_left _ _)] at h
  exact h.symm

theorem split_mass {a b : ℕ} (hc : Nat.Coprime a b) (j t : ℕ) :
    mass (a*b) j t = mass a j t * mass b j t := by
  simp only [mass, split_gcd hc, prod_mul_distrib]

private theorem combine {X : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Nat.Coprime (f u) (f v))
    (hd : ∀ u ∈ V, f u ∣ X) : (∏ u ∈ V, f u) ∣ X := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert u V hu ih =>
    have hs := subset_insert u V
    have hi := mem_insert_self u V
    rw [prod_insert hu]
    have hc : Nat.Coprime (f u) (∏ v ∈ V, f v) := by
      apply Nat.Coprime.prod_right
      intro v hv
      exact h u hi v (hs hv) (fun e => hu (e.symm ▸ hv))
    exact hc.mul_dvd_of_dvd_of_dvd (hd _ hi)
      (ih (fun v hv w hw => h v (hs hv) w (hs hw)) (fun v hv => hd _ (hs hv)))

theorem large_mass {n j t A : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (ha : A ∣ n-t) (hs : ∀ p : ℕ, p.Prime → p ∣ A → 8 ≤ p) :
    mass A j t = A := by
  apply Nat.dvd_antisymm
  · unfold mass
    apply combine _ (fun u _ => Nat.gcd_dvd_left A (j-u))
    intro u hu v hv huv
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    have h8 := hs p hp (hpu.trans (Nat.gcd_dvd_left _ _))
    have hu0 := hpu.trans (Nat.gcd_dvd_right _ _)
    have hv0 := hpv.trans (Nat.gcd_dvd_right _ _)
    rcases lt_or_gt_of_ne huv with h|h
    · have := Nat.le_of_dvd (by omega : 0 < j-u-(j-v)) (Nat.dvd_sub hu0 hv0)
      omega
    have := Nat.le_of_dvd (by omega : 0 < j-v-(j-u)) (Nat.dvd_sub hv0 hu0)
    omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp he
  by_cases hz : e = 0
  · simp [hz]
  have h8 := hs p hp ((dvd_pow_self p hz).trans he)
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact absurd hp (by decide))
  have hpe := hp8.trans_le (Nat.le_self_pow hz p)
  have hm : n % p^e = t := Eq.trans
    ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr (he.trans ha)).symm
    (Nat.mod_eq_of_lt (by omega))
  have hsj : j % p^e ≤ t := by
    by_contra! h
    have hi : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) (Nat.pos_of_ne_zero hz)
      (by rw [hm,Nat.mod_eq_of_lt hpe]; exact ht)
    exact hbad ⟨p,hp,h8,Nat.dvd_gcd hi (E699B3.dvd_choose_of_digit hp
      (by omega) (Nat.pos_of_ne_zero hz) (hm.trans_lt h))⟩
  exact (Nat.dvd_gcd he (Nat.dvd_sub_mod j)).trans
    (dvd_prod_of_mem (fun s => Nat.gcd A (j-s)) (mem_range.mpr (Nat.lt_succ_of_le hsj)))

theorem exact_row {n j t a d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (ht : t < 8) (ha : n-t = a*d) (hs : ∀ p : ℕ, p.Prime → p ∣ a → 8 ≤ p)
    (hc : Nat.Coprime a d) : full n j t = a * mass d j t := by
  have hda : a ∣ n-t := by rw [ha]; exact dvd_mul_right _ _
  rw [full, ha, split_mass hc, large_mass hij hj hbad ht hda hs]

end Erdos699.Peaks.Eight.RowProduct
