module

public import Erdos699.EightTangentDigit
public import Erdos699.EightLiftProfile

/-! # Reducing the slope of a high block

Use the complete block of e further digits. Reducing its two entries by
their gcd preserves its direction modulo every power up to the top one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2300000

def high (x p e : ℕ) := x % p^(e+e) / p^e

def reducePair (a b : ℕ) : Dir := (a / a.gcd b, b / a.gcd b)

def slope (n j p : ℕ) : Dir := reducePair (high n p (depth n 8 p)) (high j p (depth n 8 p))

theorem high_eq (x p e : ℕ) :
    x % p^(e+e) = high x p e * p^e + x % p^e := by
  have h := Nat.mod_add_div (x % p^(e+e)) (p^e)
  rw [Nat.mod_mod_of_dvd x (pow_dvd_pow p (Nat.le_add_right e e)),Nat.add_comm,Nat.mul_comm] at h
  exact h.symm

theorem high_mod (x p e : ℕ) :
    x - x % p^e ≡ high x p e * p^e [MOD p^(e+e)] := by
  apply Nat.ModEq.add_right_cancel' (x % p^e)
  rw [Nat.sub_add_cancel (Nat.mod_le _ _),← high_eq]
  exact (Nat.mod_modEq _ _).symm

theorem reduced_eq (a b : ℕ) : (reducePair a b).1*b = (reducePair a b).2*a := by
  have ha := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  change a / a.gcd b * b = b / a.gcd b * a
  calc
    _ = a / a.gcd b * (b / a.gcd b * a.gcd b) := by rw [hb]
    _ = _ := by rw [Nat.mul_left_comm,ha]

theorem high_spec {n j p t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hc : p ∈ cellSet n j t s) :
    0 < (slope n j p).1 ∧ (slope n j p).2 ≤ (slope n j p).1 ∧
      Nat.Coprime (slope n j p).1 (top n 8 p) ∧
      p^(depth n 8 p+depth n 8 p) ∣
        Nat.dist ((slope n j p).1*(j-s)) ((slope n j p).2*(n-t)) := by
  obtain ⟨hp,h8,hslt,hjs⟩ := cell_prime hc
  obtain ⟨_,hd,hz⟩ := Nat.mem_primeFactors.mp
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
  have he : 0 < depth n 8 p := ((hp.dvd_iff_one_le_factorization hz).mp hd).trans
    (short_valuation (by omega : 8 < n) hp)
  let e := depth n 8 p
  let a := high n p e
  let b := high j p e
  have hu : ¬p ∣ a := digit_unit (by omega : 8 < n) hp he
  have ha : 0 < a := Nat.pos_of_ne_zero fun ha => hu (ha ▸ dvd_zero p)
  have hjn : j % p^(e+e) ≤ n % p^(e+e) := by
    by_contra! h
    exact hbad ⟨p,hp,h8.le,Nat.dvd_gcd hd
      (E699B3.dvd_choose_of_digit hp (by omega) (show 0 < e+e by unfold e; omega) h)⟩
  have hb : b ≤ a := Nat.div_le_div_right hjn
  have hv : 0 < (slope n j p).1 :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left b ha)
  have hco : Nat.Coprime (slope n j p).1 (top n 8 p) := by
    apply Nat.Coprime.pow_right
    exact ((hp.coprime_iff_not_dvd.mpr hu).symm).of_dvd_left
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  refine ⟨hv,Nat.div_le_div_right hb,hco,?_⟩
  rw [← hslt,← hjs]
  apply (LiftDigit.direction_iff hp.pos (le_refl e) (high_mod j p e) (high_mod n p e)
    (slope n j p).1 (slope n j p).2).mpr
  exact congrArg (fun x => x % p ^ e) (reduced_eq a b)

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
