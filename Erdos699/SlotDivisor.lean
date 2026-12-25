module

public import Erdos699.AsymSize

/-!
# A common factor for a pair of asymmetric Padé forms

Put U = a r, V = w r. For degrees (2U,V+s,V) with s equal to zero
or one, multiplying either form by (V+1) times (2U choose U) makes
all of its coefficients divisible by (U+V choose U). No integrality
of the corresponding factorial ratio is required.
-/

@[expose] public section
namespace Erdos699.Pade.Slot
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

private theorem coefficient_carry {q U V k z i j : ℕ} (hq : 1 < q)
    (hk : V ≤ k) (hk' : k ≤ V+1) (hz : V ≤ z) (hz' : z ≤ V+1) (hij : i+j = k) :
    (if q ≤ U%q + V%q then 1 else 0) ≤
    (if q ≤ U%q + U%q then 1 else 0) + (if q ≤ 1%q + V%q then 1 else 0) +
    ((if q ≤ i%q + (2*U)%q then 1 else 0) + (if q ≤ j%q + z%q then 1 else 0)) := by
  have hq' : 0 < q := by omega
  have h1 := residue_add hq' U U
  have h2 := residue_add hq' V 1
  have h3 := residue_add hq' i j
  rw [show U+U = 2*U by omega] at h1
  rw [hij] at h3
  rw [Nat.mod_eq_of_lt hq] at h2 ⊢
  by_cases hc : q ≤ U%q + V%q
  · by_cases h : q ≤ U%q + U%q
    · rw [ite_eq_left h, ite_eq_left hc]; omega
    by_cases h' : q ≤ 1 + V%q
    · rw [ite_eq_left h', ite_eq_left hc]; omega
    have ht : V%q ≤ k%q := by
      rcases show k = V ∨ k = V+1 by omega with rfl | rfl <;> omega
    have hu : V%q ≤ z%q := by
      rcases show z = V ∨ z = V+1 by omega with rfl | rfl <;> omega
    rw [ite_eq_left hc]
    split_ifs <;> omega
  · rw [ite_eq_right hc]; omega

theorem coefficient_dvd {U V k z i j : ℕ}
    (hk : V ≤ k) (hk' : k ≤ V+1) (hz : V ≤ z) (hz' : z ≤ V+1) (hij : i+j = k) :
    (U+V).choose U ∣ ((2*U).choose U * (V+1)) *
      ((2*U+1).multichoose i * (z+1).multichoose j) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show 2*U+1+i-1 = i+2*U by omega,
    show z+1+j-1 = j+z by omega, ← Nat.choose_one_right (V+1)]
  have hd := (Nat.choose_pos (by omega : U ≤ U+V)).ne'
  have ha := (Nat.choose_pos (by omega : U ≤ 2*U)).ne'
  have hb := (Nat.choose_pos (by omega : 1 ≤ V+1)).ne'
  have hi := (Nat.choose_pos (by omega : i ≤ i+2*U)).ne'
  have hj := (Nat.choose_pos (by omega : j ≤ j+z)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hd
    (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hi hj))).mp
  intro p hp
  let b := Nat.log p (2*U+2*V+10) + 1
  have hlog {m : ℕ} (h : m ≤ 2*U+2*V+10) : Nat.log p m < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right h)
  rw [Nat.factorization_mul (mul_ne_zero ha hb) (mul_ne_zero hi hj),
    Nat.factorization_mul ha hb, Nat.factorization_mul hi hj]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [Nat.factorization_choose hp (by omega : U ≤ U+V) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : U ≤ 2*U) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : 1 ≤ V+1) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : i ≤ i+2*U) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : j ≤ j+z) (hlog (by omega))]
  simp only [show 2*U-U = U by omega, Nat.add_sub_cancel, Nat.add_sub_cancel_left,
    card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd'
  exact coefficient_carry (one_lt_pow₀ hp.one_lt (by have := (mem_Ico.mp hd').1; omega))
    hk hk' hz hz' hij

theorem form_dvd {U V k z : ℕ}
    (hk : V ≤ k) (hk' : k ≤ V+1) (hz : V ≤ z) (hz' : z ≤ V+1) (X Y : ℤ) :
    ((U+V).choose U : ℤ) ∣ (((2*U).choose U * (V+1) : ℕ) : ℤ) *
      R (k+1) (2*U+1) (z+1) X Y := by
  rw [R, Finset.mul_sum]
  apply dvd_sum
  intro w hw
  rw [← mul_assoc, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact_mod_cast coefficient_dvd hk hk' hz hz' (mem_antidiagonal.mp hw)

theorem ratio_of_factorials {U V L r : ℕ}
    (h : (V+1)*L^r * (2*U).factorial * V.factorial ≤ U.factorial * (U+V).factorial) :
    ((2*U).choose U * (V+1)) * L^r ≤ (U+V).choose U := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : U ≤ 2*U)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : U ≤ U+V)
  rw [show 2*U-U=U by omega] at h1
  rw [Nat.add_sub_cancel_left] at h2
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < U.factorial*U.factorial*V.factorial)
  calc
    _ = (V+1)*L^r * (2*U).factorial * V.factorial := by rw [← h1]; ring
    _ ≤ U.factorial * (U+V).factorial := h
    _ = _ := by rw [← h2]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem factorial5 {r : ℕ} (hr : 160 ≤ r) :
    (8*r+1)*5^r * (2*r).factorial * (8*r).factorial ≤
      (1*r).factorial * (9*r).factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have h : (8*(r+1)+1)*5*((2*r+1)*(2*r+2))*((8*r+1)*(8*r+2)*(8*r+3)*(8*r+4)*(8*r+5)*(8*r+6)*(8*r+7)*(8*r+8)) ≤
        (8*r+1)*(((1*r+1))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
      ring_nf
      omega
    rw [show 2*(r+1) = 2*r+1+1 by omega]
    rw [Nat.factorial_succ (2*r+1), Nat.factorial_succ (2*r)]
    rw [show 8*(r+1) = 8*r+1+1+1+1+1+1+1+1 by omega]
    rw [Nat.factorial_succ (8*r+1+1+1+1+1+1+1), Nat.factorial_succ (8*r+1+1+1+1+1+1), Nat.factorial_succ (8*r+1+1+1+1+1), Nat.factorial_succ (8*r+1+1+1+1), Nat.factorial_succ (8*r+1+1+1), Nat.factorial_succ (8*r+1+1), Nat.factorial_succ (8*r+1), Nat.factorial_succ (8*r)]
    rw [show 1*(r+1) = 1*r+1 by omega]
    rw [Nat.factorial_succ (1*r)]
    rw [show 9*(r+1) = 9*r+1+1+1+1+1+1+1+1+1 by omega]
    rw [Nat.factorial_succ (9*r+1+1+1+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1), Nat.factorial_succ (9*r+1+1+1), Nat.factorial_succ (9*r+1+1), Nat.factorial_succ (9*r+1), Nat.factorial_succ (9*r)]
    rw [pow_succ]
    calc
      _ = (8*(r+1)+1)*5*((2*r+1)*(2*r+2))*((8*r+1)*(8*r+2)*(8*r+3)*(8*r+4)*(8*r+5)*(8*r+6)*(8*r+7)*(8*r+8)) * (5^r * (2*r).factorial * (8*r).factorial) := by ring
      _ ≤ (8*r+1)*(((1*r+1))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) * (5^r * (2*r).factorial * (8*r).factorial) := Nat.mul_le_mul_right _ h
      _ = (((1*r+1))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) * ((8*r+1)*5^r * (2*r).factorial * (8*r).factorial) := by ring
      _ ≤ (((1*r+1))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) * ((1*r).factorial * (9*r).factorial) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem ratio5 {r : ℕ} (hr : 160 ≤ r) :
    ((2*(1*r)).choose (1*r) * (8*r+1)) * 5^r ≤ (1*r+8*r).choose (1*r) := by
  apply ratio_of_factorials
  rw [show 2*(1*r) = 2*r by omega, show 1*r+8*r = 9*r by omega]
  exact factorial5 hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem factorial7 {r : ℕ} (hr : 160 ≤ r) :
    (7*r+1)*7^r * (4*r).factorial * (7*r).factorial ≤
      (2*r).factorial * (9*r).factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have h : (7*(r+1)+1)*7*((4*r+1)*(4*r+2)*(4*r+3)*(4*r+4))*((7*r+1)*(7*r+2)*(7*r+3)*(7*r+4)*(7*r+5)*(7*r+6)*(7*r+7)) ≤
        (7*r+1)*(((2*r+1)*(2*r+2))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
      ring_nf
      omega
    rw [show 4*(r+1) = 4*r+1+1+1+1 by omega]
    rw [Nat.factorial_succ (4*r+1+1+1), Nat.factorial_succ (4*r+1+1), Nat.factorial_succ (4*r+1), Nat.factorial_succ (4*r)]
    rw [show 7*(r+1) = 7*r+1+1+1+1+1+1+1 by omega]
    rw [Nat.factorial_succ (7*r+1+1+1+1+1+1), Nat.factorial_succ (7*r+1+1+1+1+1), Nat.factorial_succ (7*r+1+1+1+1), Nat.factorial_succ (7*r+1+1+1), Nat.factorial_succ (7*r+1+1), Nat.factorial_succ (7*r+1), Nat.factorial_succ (7*r)]
    rw [show 2*(r+1) = 2*r+1+1 by omega]
    rw [Nat.factorial_succ (2*r+1), Nat.factorial_succ (2*r)]
    rw [show 9*(r+1) = 9*r+1+1+1+1+1+1+1+1+1 by omega]
    rw [Nat.factorial_succ (9*r+1+1+1+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1+1), Nat.factorial_succ (9*r+1+1+1+1), Nat.factorial_succ (9*r+1+1+1), Nat.factorial_succ (9*r+1+1), Nat.factorial_succ (9*r+1), Nat.factorial_succ (9*r)]
    rw [pow_succ]
    calc
      _ = (7*(r+1)+1)*7*((4*r+1)*(4*r+2)*(4*r+3)*(4*r+4))*((7*r+1)*(7*r+2)*(7*r+3)*(7*r+4)*(7*r+5)*(7*r+6)*(7*r+7)) * (7^r * (4*r).factorial * (7*r).factorial) := by ring
      _ ≤ (7*r+1)*(((2*r+1)*(2*r+2))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) * (7^r * (4*r).factorial * (7*r).factorial) := Nat.mul_le_mul_right _ h
      _ = (((2*r+1)*(2*r+2))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) * ((7*r+1)*7^r * (4*r).factorial * (7*r).factorial) := by ring
      _ ≤ (((2*r+1)*(2*r+2))*((9*r+1)*(9*r+2)*(9*r+3)*(9*r+4)*(9*r+5)*(9*r+6)*(9*r+7)*(9*r+8)*(9*r+9))) * ((2*r).factorial * (9*r).factorial) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem ratio7 {r : ℕ} (hr : 160 ≤ r) :
    ((2*(2*r)).choose (2*r) * (7*r+1)) * 7^r ≤ (2*r+7*r).choose (2*r) := by
  apply ratio_of_factorials
  rw [show 2*(2*r) = 4*r by omega, show 2*r+7*r = 9*r by omega]
  exact factorial7 hr

end Erdos699.Pade.Slot
