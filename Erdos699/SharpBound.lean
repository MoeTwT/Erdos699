module

public import Erdos699.PadeScaled

/-!
# Using the extracted common divisor at two consecutive degrees
-/

@[expose] public section
namespace Erdos699.Pade.Sharp

def cost (A B H S w t : ℕ) : Prop :=
  (H^10 + 33*(B^8)^10*B^w) * (2*(27*A)^t) ≤ (S^w * 4^t)*H^10

def seed (A B P Q H : ℕ) : Prop :=
  A = B+1 ∧ 0 < B ∧ P ∣ A ∧ Q ∣ B ∧ 1 < H ∧
  (27*A)^4 * H ≤ (P*Q)^8 * 6 * 4^4 ∧ B^8 ≤ H ∧
  cost A B H (P*Q) 1 0 ∧ cost A B H (P*Q) 3 1

instance (A B P Q H : ℕ) : Decidable (seed A B P Q H) := by
  unfold seed cost
  infer_instance

private theorem impossible {A B H S Y r w t : ℕ}
    (ha : 0 < A) (hH : (27*A)^4*H ≤ S^8*6*4^4) (hb : B^8 ≤ H)
    (hc : cost A B H S w t) (hr : 80 ≤ r) (hy : Y < H^r)
    (h : S^(8*r+w)*6^r*4^(4*r+t) ≤ (Y+33*B^(8*r+w)) * (2*(27*A)^(4*r+t))) : False := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : 10 ≤ r)
  have hl : Y + 33*B^(8*r+w) < (H^10+33*(B^8)^10*B^w)*H^v := by
    rw [pow_add B (8*r) w, pow_mul B 8 r, add_mul, ← pow_add, ← hv]
    apply Nat.add_lt_add_of_lt_of_le hy
    rw [hv, pow_add]
    calc
      _ ≤ 33 * ((B^8)^10 * H^v * B^w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hb _)))
      _ = _ := by ring
  have hs : (Y+33*B^(8*r+w))*(2*(27*A)^t) < (S^w*4^t)*H^r := by
    calc
      _ < ((H^10+33*(B^8)^10*B^w)*H^v)*(2*(27*A)^t) :=
        Nat.mul_lt_mul_of_pos_right hl (by positivity)
      _ = ((H^10+33*(B^8)^10*B^w)*(2*(27*A)^t))*H^v := by ring
      _ ≤ ((S^w*4^t)*H^10)*H^v := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [mul_assoc, ← pow_add, ← hv]
  apply (not_lt_of_ge h)
  calc
    _ = ((Y+33*B^(8*r+w))*(2*(27*A)^t))*((27*A)^4)^r := by
      rw [pow_add (27*A) (4*r) t, pow_mul]; ring
    _ < ((S^w*4^t)*H^r)*((27*A)^4)^r := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = (S^w*4^t)*((27*A)^4*H)^r := by rw [mul_pow]; ring
    _ ≤ (S^w*4^t)*(S^8*6*4^4)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
    _ = _ := by
      rw [mul_pow, mul_pow, pow_add S, pow_mul S, pow_add 4 (4*r) t, pow_mul 4 4]
      ring

theorem not_both {A B P Q H n X Y : ℕ} (h : seed A B P Q H) (hn : H^80 ≤ n)
    (hy : 0 < Y) (hyn : Y ≤ n) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hpx : P^(8*Nat.log H n+11) ∣ X) (hqy : Q^(8*Nat.log H n+11) ∣ Y) : False := by
  obtain ⟨ha,hb,hpa,hqb,hh,hH,hB,hcost0,hcost1⟩ := h
  let r := Nat.log H n + 1
  have hr : 80 ≤ r := (Nat.le_log_of_pow_le hh hn).trans (Nat.le_succ _)
  have hy' : Y < H^r := hyn.trans_lt (Nat.lt_pow_succ_log_self hh n)
  have he : (-1 : ℤ)^(4*r) = 1 := by rw [pow_mul]; norm_num
  have he' : (-1 : ℤ)^(4*r+1) = -1 := by rw [pow_succ, he, one_mul]
  rcases Nat.le_total X Y with h | h
  · have hl : 2*(4*r)+1 ≤ 8*Nat.log H n+11 := by unfold r; omega
    have hs := signed_bound (Or.inl rfl) hr ha hb hpa hqb
      ((pow_dvd_pow P hl).trans hpx) ((pow_dvd_pow Q hl).trans hqy) hy
      (by rw [he, one_mul]; omega)
    rw [show 2*(4*r)+1 = 8*r+1 by omega] at hs
    exact impossible (by omega) hH hB hcost0 hr hy' hs
  · have hl : 2*(4*r+1)+1 ≤ 8*Nat.log H n+11 := by unfold r; omega
    have hs := signed_bound (Or.inr rfl) hr ha hb hpa hqb
      ((pow_dvd_pow P hl).trans hpx) ((pow_dvd_pow Q hl).trans hqy) hy
      (by rw [he', neg_one_mul]; omega)
    rw [show 2*(4*r+1)+1 = 8*r+3 by omega] at hs
    exact impossible (by omega) hH hB hcost1 hr hy' hs

end Erdos699.Pade.Sharp
