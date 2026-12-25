module

public import Erdos699.Pade

/-!
# Removing a common factor from the symmetric forms

Whenever k = 4r or 4r+1, each coefficient of the degree-k form, multiplied
by (4r+1) times (3r choose r), is divisible by (6r choose 2r). The proof
checks the carry condition for each prime power independently.
-/

@[expose] public section

namespace Erdos699.Pade
open Finset

private theorem residue_add {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (a + b) % q = a%q + b%q ∨ (a + b) % q + q = a%q + b%q := by
  rw [Nat.add_mod a b]
  rcases lt_or_ge (a%q + b%q) q with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have ha := Nat.mod_lt a hq
    have hb := Nat.mod_lt b hq
    right
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : a%q + b%q - q < q)]
    omega

private theorem coefficient_carry {q r k i j : ℕ} (hq : 1 < q)
    (hk : k = 4*r ∨ k = 4*r+1) (hij : i+j = k) :
    (if q ≤ (2*r)%q + (4*r)%q then 1 else 0) ≤
    (if q ≤ r%q + (2*r)%q then 1 else 0) + (if q ≤ 1%q + (4*r)%q then 1 else 0) +
    ((if q ≤ i%q + k%q then 1 else 0) + (if q ≤ j%q + k%q then 1 else 0)) := by
  have hq' : 0 < q := by omega
  have h1 := residue_add hq' r r
  have h2 := residue_add hq' (2*r) (2*r)
  have h3 := residue_add hq' (4*r) 1
  have h4 := residue_add hq' i j
  rw [show r+r = 2*r by omega] at h1
  rw [show 2*r+2*r = 4*r by omega] at h2
  rw [hij] at h4
  rw [Nat.mod_eq_of_lt hq] at h3 ⊢
  by_cases hc : q ≤ (2*r)%q + (4*r)%q
  · by_cases h : q ≤ r%q + (2*r)%q
    · rw [ite_eq_left h, ite_eq_left hc]; omega
    by_cases h' : q ≤ 1 + (4*r)%q
    · rw [ite_eq_left h', ite_eq_left hc]; omega
    have hz : 2*q ≤ 3*((4*r)%q) := by omega
    have hz' : 2*q ≤ 3*(k%q) := by rcases hk with rfl | rfl <;> omega
    rw [ite_eq_left hc]
    split_ifs <;> omega
  · rw [ite_eq_right hc]; omega

theorem coefficient_dvd {r k i j : ℕ} (hk : k = 4*r ∨ k = 4*r+1) (hij : i+j = k) :
    (6*r).choose (2*r) ∣ ((3*r).choose r * (4*r+1)) *
      ((k+1).multichoose i * (k+1).multichoose j) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show k+1+i-1 = i+k by omega,
    show k+1+j-1 = j+k by omega, ← Nat.choose_one_right (4*r+1)]
  have hd := (Nat.choose_pos (by omega : 2*r ≤ 6*r)).ne'
  have ha := (Nat.choose_pos (by omega : r ≤ 3*r)).ne'
  have hb := (Nat.choose_pos (by omega : 1 ≤ 4*r+1)).ne'
  have hi := (Nat.choose_pos (by omega : i ≤ i+k)).ne'
  have hj := (Nat.choose_pos (by omega : j ≤ j+k)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hd
    (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hi hj))).mp
  intro p hp
  let b := Nat.log p (10*r+10) + 1
  have hlog {m : ℕ} (h : m ≤ 10*r+10) : Nat.log p m < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right h)
  rw [Nat.factorization_mul (mul_ne_zero ha hb) (mul_ne_zero hi hj),
    Nat.factorization_mul ha hb, Nat.factorization_mul hi hj]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [Nat.factorization_choose hp (by omega : 2*r ≤ 6*r) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : r ≤ 3*r) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : 1 ≤ 4*r+1) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : i ≤ i+k) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : j ≤ j+k) (hlog (by omega))]
  simp only [show 6*r-2*r = 4*r by omega, show 3*r-r = 2*r by omega, Nat.add_sub_cancel,
    Nat.add_sub_cancel_left, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd'
  exact coefficient_carry (one_lt_pow₀ hp.one_lt (by have := (mem_Ico.mp hd').1; omega)) hk hij

theorem form_dvd {r k : ℕ} (hk : k = 4*r ∨ k = 4*r+1) (X Y : ℤ) :
    ((6*r).choose (2*r) : ℤ) ∣ (((3*r).choose r * (4*r+1) : ℕ) : ℤ) * form k X Y := by
  rw [form, R, Finset.mul_sum]
  apply dvd_sum
  intro z hz
  rw [← mul_assoc, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact_mod_cast coefficient_dvd hk (mem_antidiagonal.mp hz)

theorem vandermonde_lower (r : ℕ) :
    ((3*r).choose r)^2 ≤ (6*r).choose (2*r) := by
  rw [show 6*r = 3*r+3*r by omega, Nat.add_choose_eq, sq]
  exact single_le_sum (f := fun z : ℕ × ℕ => (3*r).choose z.1 * (3*r).choose z.2)
    (a := (r,r)) (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (by simp [two_mul]))


private theorem factorial_lower {r : ℕ} (hr : 80 ≤ r) :
    (4*r+1)*6^r * r.factorial * (2*r).factorial ≤ (3*r).factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have h : (4*(r+1)+1)*6*(r+1)*(2*r+1)*(2*r+2) ≤
        (4*r+1)*((3*r+1)*(3*r+2)*(3*r+3)) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
      ring_nf
      omega
    rw [show 2*(r+1) = 2*r+1+1 by omega, show 3*(r+1) = 3*r+1+1+1 by omega,
      Nat.factorial_succ r, Nat.factorial_succ (2*r+1), Nat.factorial_succ (2*r),
      Nat.factorial_succ (3*r+1+1), Nat.factorial_succ (3*r+1), Nat.factorial_succ (3*r),
      pow_succ]
    calc
      _ = (4*(r+1)+1)*6*(r+1)*(2*r+1)*(2*r+2) * (6^r * r.factorial * (2*r).factorial) := by ring
      _ ≤ (4*r+1)*((3*r+1)*(3*r+2)*(3*r+3)) * (6^r * r.factorial * (2*r).factorial) :=
        Nat.mul_le_mul_right _ h
      _ = ((3*r+1)*(3*r+2)*(3*r+3)) * ((4*r+1)*6^r * r.factorial * (2*r).factorial) := by ring
      _ ≤ ((3*r+1)*(3*r+2)*(3*r+3)) * (3*r).factorial := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem divisor_lower {r : ℕ} (hr : 80 ≤ r) :
    ((3*r).choose r * (4*r+1)) * 6^r ≤ (6*r).choose (2*r) := by
  have h : (4*r+1)*6^r ≤ (3*r).choose r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos r)
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (2*r))
    have he := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 3*r)
    rw [show 3*r-r = 2*r by omega] at he
    rw [he]
    exact factorial_lower hr
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans (by rw [← sq]; exact vandermonde_lower r)

end Erdos699.Pade
