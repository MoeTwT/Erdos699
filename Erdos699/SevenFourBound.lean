module

public import Erdos699.TenTail
public import Erdos699.SevenFourSharpForms

/-!
# Divisibility and height for the four-point comparison

Choose r just above log base H of 5n. If all three levels are too large,
the linear form q − (n−1)p is divisible by 180 times the r-th power of
the product of the three blocks. The two height bounds put its absolute
value strictly below this divisor.
-/

@[expose] public section
namespace Erdos699.Seven.Four
open Peaks Peaks.Slots

set_option exponentiation.threshold 7000000

structure Cost where
  l : ℕ
  f : ℕ
  g : ℕ

def Cost.ok (c : Cost) (p u d H : ℕ) : Prop :=
  c.l ≤ u ∧ p^(2400*c.l) ≤ H^c.f ∧
    5^c.f * p^(2400*(c.l+d)) ≤ (2^524288)^c.g

instance (c : Cost) (p u d H : ℕ) : Decidable (c.ok p u d H) := by
  unfold Cost.ok
  infer_instance

structure Row where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  H : ℕ
  c2 : Cost
  c3 : Cost
  c5 : Cost

def Row.M (R : Row) := 2^R.c2.l * 3^R.c3.l * 5^R.c5.l

def Row.sharpOK (R : Row) : Prop :=
  0 < R.b ∧ R.a + R.b = R.x + R.y ∧ R.x < R.a ∧ R.y ≤ R.a ∧ 6*R.b+1 ≤ R.y ∧
  1 < R.H ∧ R.H * (82^R.b * 13^R.a * 81^R.x) ≤ R.M * (81^R.b * 9^(R.a-R.x) * 4^R.x) ∧
  83^R.a ≤ R.M * ((R.y-1).choose R.b) ∧
  R.c2.ok 2 (2*(R.a+R.b)) 2 R.H ∧ R.c3.ok 3 (4*(R.a-R.y)) 2 R.H ∧
  R.c5.ok 5 (R.a+R.b) 1 R.H

instance (R : Row) : Decidable R.sharpOK := by unfold Row.sharpOK; infer_instance

def Row.cap (R : Row) (n : ℕ) : Prop :=
  Ten.level n 7 2 ≤ R.c2.f + R.c2.g ∨ Ten.level n 7 3 ≤ R.c3.f + R.c3.g ∨
    Ten.level n 7 5 ≤ R.c5.f + R.c5.g

private theorem contributes {n p u d H : ℕ} {c : Cost} (hn : 2^524288 ≤ n)
    (hp : 0 < p) (h : c.ok p u d H) (hl : c.f + c.g < Ten.level n 7 p) :
    p^(c.l * (Nat.log H (5*n)+1) + d) ∣ top n 7 p := by
  let k := Nat.log H (5*n)
  have hmain : (p^(2400*c.l))^k ≤ (5*n)^c.f := by
    apply (Nat.pow_le_pow_left h.2.1 k).trans
    rw [← pow_mul, Nat.mul_comm c.f k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self H (by omega : 5*n ≠ 0)) _
  have he : (p^(c.l*(k+1)+d))^2400 ≤ n^(c.f+c.g) := by
    calc
      _ = (p^(2400*c.l))^k * p^(2400*(c.l+d)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      _ ≤ (5*n)^c.f * p^(2400*(c.l+d)) := Nat.mul_le_mul_right _ hmain
      _ = n^c.f * (5^c.f * p^(2400*(c.l+d))) := by
        rw [mul_pow, Nat.mul_comm (5^c.f) (n^c.f), Nat.mul_assoc]
      _ ≤ n^c.f * n^c.g := Nat.mul_le_mul_left _ (h.2.2.trans (Nat.pow_le_pow_left hn _))
      _ = _ := (pow_add n c.f c.g).symm
  apply pow_dvd_pow
  by_contra! hlt
  exact (not_le_of_gt hl) (Nat.clog_le_of_le_pow
    ((Nat.pow_le_pow_left (Nat.pow_le_pow_right hp hlt.le) 2400).trans he))

private theorem linear {d s n : ℕ} {p q : ℤ} (hs : s ≤ n) (hd : d ∣ n-s)
    (hq : (d:ℤ) ∣ q - ((s:ℤ)-1)*p) :
    d ∣ (q - ((n:ℤ)-1)*p).natAbs := by
  have hx : (d:ℤ) ∣ (n:ℤ)-s := by
    rw [← Nat.cast_sub hs]
    exact_mod_cast hd
  have hz : (d:ℤ) ∣ q - ((n:ℤ)-1)*p := by
    rw [show q - ((n:ℤ)-1)*p = q - ((s:ℤ)-1)*p - ((n:ℤ)-s)*p by ring]
    exact dvd_sub hq (dvd_mul_of_dvd_left hx _)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz

private theorem product_bound {i j k r z : ℕ}
    (h2 : 2^(i*r+2) ∣ z) (h3 : 3^(j*r+2) ∣ z) (h5 : 5^(k*r+1) ∣ z)
    (hz : 0 < z) : 180 * (2^i * 3^j * 5^k)^r ≤ z := by
  have h23 := (by decide : Nat.Coprime 2 3).pow (i*r+2) (j*r+2)
  have h25 := (by decide : Nat.Coprime 2 5).pow (i*r+2) (k*r+1)
  have h35 := (by decide : Nat.Coprime 3 5).pow (j*r+2) (k*r+1)
  have hd := (h25.mul_left h35).mul_dvd_of_dvd_of_dvd (h23.mul_dvd_of_dvd_of_dvd h2 h3) h5
  apply le_of_eq_of_le _ (Nat.le_of_dvd hz hd)
  simp only [mul_pow, pow_add, pow_mul]
  ring

private theorem cancel_cost {d H P M r z K : ℕ} (hd : 0 < d)
    (h : H*P ≤ M*d) (hz : d^r*z ≤ K*P^r) : H^r*z ≤ K*M^r := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hd r)
  calc
    _ = H^r * (d^r*z) := by rw [Nat.mul_left_comm]
    _ ≤ H^r * (K*P^r) := Nat.mul_le_mul_left _ hz
    _ = K * (H*P)^r := by rw [mul_pow, Nat.mul_left_comm]
    _ ≤ K * (M*d)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h r)
    _ = _ := by rw [mul_pow, ← Nat.mul_assoc, Nat.mul_comm _ (d^r)]

private theorem sharp_small {H P Q M U V n r : ℕ} {p q : ℤ} (hn : 1 ≤ n)
    (hM : 0 < M) (hu : 0 < U) (hv : 0 < V) (h₁ : H*P ≤ M*U) (h₂ : Q ≤ M*V)
    (hr : 5*n < H^r) (hp : U^r * p.natAbs ≤ 527 * P^r)
    (hq : V^r * q.natAbs ≤ 10 * Q^r) :
    (q - ((n:ℤ)-1)*p).natAbs < 180 * M^r := by
  have ha : 5 * (((n:ℤ)-1)*p).natAbs ≤ 527 * M^r := by
    rw [Int.natAbs_mul, ← Nat.mul_assoc]
    have hn' : ((n:ℤ)-1).natAbs ≤ n := by omega
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 5 hn').trans hr.le)).trans
      (cancel_cost hu h₁ hp)
  have hb := cancel_cost hv (show 1*Q ≤ M*V by rw [one_mul]; exact h₂) hq
  rw [one_pow, one_mul] at hb
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans_lt
  rw [Int.natAbs_neg]
  have hm := pow_pos hM r
  omega

theorem Row.sharpbound {n : ℕ} (R : Row) (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n-2) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n)
    (h : R.sharpOK) (hf : ∀ r : ℕ, 0 < r → SharpForms R.a R.b R.x R.y n r) : R.cap n := by
  obtain ⟨_,_,_,_,hy,hH,hP,hQ,hc2,hc3,hc5⟩ := h
  unfold Row.cap
  by_contra! he
  obtain ⟨a,b,c⟩ := he
  let r := Nat.log R.H (5*n) + 1
  obtain ⟨p,q,hpq,hqp,hq,hne,hp,hq'⟩ := hf r (by unfold r; omega)
  let z := (q - ((n:ℤ)-1)*p).natAbs
  have d2 : 2^(R.c2.l*r+2) ∣ z := by
    apply linear (by omega : 2 ≤ n) ((contributes hn (by decide) hc2 a).trans h2)
    have ht := Nat.mul_le_mul_right r hc2.1
    norm_num only [Nat.cast_pow, Nat.cast_ofNat, show (2:ℤ)-1 = 1 by decide, one_mul]
    rw [show (4:ℤ) = 2^2 by decide, ← pow_mul] at hpq
    exact (pow_dvd_pow _ ((Nat.add_le_add_right ht 2).trans_eq (by ring))).trans hpq
  have d3 : 3^(R.c3.l*r+2) ∣ z := by
    apply linear (by omega : 1 ≤ n) ((contributes hn (by decide) hc3 b).trans h3)
    have ht := Nat.mul_le_mul_right r hc3.1
    norm_num only [Nat.cast_pow, Nat.cast_ofNat, sub_self, zero_mul, sub_zero]
    rw [show (9:ℤ) = 3^2 by decide, ← pow_mul] at hq
    exact (pow_dvd_pow _ ((Nat.add_le_add_right ht 2).trans_eq (by ring))).trans hq
  have d5 : 5^(R.c5.l*r+1) ∣ z := by
    apply linear (by omega : 0 ≤ n)
      (show 5^(R.c5.l*r+1) ∣ n-0 from (contributes hn (by decide) hc5 c).trans h5)
    have ht := Nat.mul_le_mul_right r hc5.1
    norm_num only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_sub, neg_mul, one_mul,
      sub_neg_eq_add]
    exact (pow_dvd_pow _ (by omega)).trans hqp
  have lower : 180 * R.M^r ≤ z := product_bound d2 d3 d5 (Int.natAbs_pos.mpr hne)
  exact (not_lt_of_ge lower) (sharp_small (by omega) (by unfold Row.M; positivity)
    (by positivity) (Nat.choose_pos (by omega)) hP hQ
    (Nat.lt_pow_succ_log_self hH (5*n)) hp hq')

end Erdos699.Seven.Four
