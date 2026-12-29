module

public import Erdos699.CubicHessianFloor

/-!
# A joint bound for the odd divisors of the row and the dyadic part of j

The Hessian estimates control the full factor G*d before the power
of two is split off. Odd divisors of n and powers of two dividing j
are coprime divisors of this same factor. The discriminant retains
more information when the column is odd or is twice an odd number.
-/

@[expose] public section
namespace Erdos699I3

def columnFactor (j : ℕ) : ℕ :=
  if j % 2 = 1 then 24192 else if j % 4 = 2 then 63504 else 24144

private theorem refined_factor {n j e : ℕ}
    (he : 1509 ≤ e) (hp : Hessian.ByParity (n.gcd j) e)
    (h : ∀ t : ℕ, 2^t ∣ j → 2^t ∣ n.gcd j) :
    columnFactor j ≤ 16*e := by
  have hd := Nat.gcd_dvd_right n j
  unfold columnFactor
  split
  · have ho : Odd (n.gcd j) := by
      rw [Nat.odd_iff]
      by_contra! heven
      have ht : 2 ∣ n.gcd j := by omega
      have := ht.trans hd
      omega
    have := hp.1 ho
    omega
  split
  · have heven : 2 ∣ n.gcd j := h 1 (by simp; omega)
    have hn : ¬4 ∣ n.gcd j := fun h4 => by have := h4.trans hd; omega
    have := hp.2.2 (by omega)
    omega
  omega

theorem i3_mixed_part {n j : ℕ} (hj : 3 < j) (hjn : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j))
    {t u : ℕ} (ht : 2^t ∣ j) (hu : u ∣ n) (ho : Odd u) :
    columnFactor j * (2^t * u)^4 < 27*n := by
  have hg : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (n.choose 3) (n.choose j) → p = 2 := by
    intro p hp hd
    have := hp.two_le
    by_contra hne
    exact hbad ⟨p,hp,by omega,hd⟩
  have hn : 2*j ≤ n := by omega
  obtain ⟨m⟩ := Form.exists_model hj hn hg
  have hJ : j=n.gcd j*m.J := m.col.trans (by rw [m.gcd])
  have lift (s : ℕ) (hs : 2^s ∣ j) : 2^s ∣ n.gcd j :=
    ((Nat.coprime_two_left.mpr m.odd).pow_left s).dvd_of_dvd_mul_right (hJ ▸ hs)
  obtain ⟨a,d,e,_,hd,hr,_,_,_,_,_,_,he,_,_,hp,_,_,_,hbound,_⟩ := i3_hessian_floor hj hn hg
  have hodd : u ∣ n.gcd j*d :=
    ((Nat.coprime_two_right.mpr ho).pow_right a).dvd_of_dvd_mul_right (hr ▸ hu)
  have hboth : 2^t*u ∣ n.gcd j*d :=
    ((Nat.coprime_two_left.mpr ho).pow_left t).mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_left (lift t ht) _) hodd
  have hpos := Nat.gcd_pos_of_pos_left j (show 0 < n by omega)
  have hm := Nat.le_of_dvd (Nat.mul_pos hpos (show 0 < d by omega)) hboth
  exact lt_of_le_of_lt (Nat.mul_le_mul (refined_factor he hp lift)
    (Nat.pow_le_pow_left hm 4)) hbound

/-- With the entire odd part of the row the test becomes cubic. -/
theorem i3_mixed_test {n j s t u : ℕ} (hj : 3 < j) (hjn : j ≤ n/2)
    (hr : n = 2^s*u) (ho : Odd u) (ht : 2^t ∣ j)
    (h : 27*2^s ≤ columnFactor j * (2^t)^4 * u^3) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hbad
  have hd : u ∣ n := ⟨2^s,hr.trans (mul_comm _ _)⟩
  have hc := i3_mixed_part hj hjn hbad ht hd ho
  rw [mul_pow, pow_succ u 3, hr, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hc
  exact hc.not_ge (Nat.mul_le_mul_right u h)

end Erdos699I3
