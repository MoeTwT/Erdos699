module

public import Erdos699.SlotForms

/-!
# Effective separation from a numerical Padé seed
-/

@[expose] public section
namespace Erdos699.Pade.Slot
open Asym

def seed (A B D P Q x y z R T H t L : ℕ) : Prop :=
  let S := P^(x+z)*Q^(x+y)*L
  let E := A^x*D^(y+z)*R
  let G := A^(x+z)*B^y*T
  boost x y z L ∧ 160 ≤ t ∧ A = B+D ∧ 0 < B ∧ 0 < D ∧ P ∣ A ∧ Q ∣ B ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
  0 < R ∧ 1 < H ∧
  (x+(y+z))^(x+(y+z)) ≤ x^x*(y+z)^(y+z)*R ∧
  (z+y)^(z+y) ≤ z^z*y^y*T ∧
  E*H ≤ S ∧ G ≤ S ∧
  2*((x+(y+z))^2*D^2) ≤ (P*Q)*H ∧
  2*(33*(z+y)*A*B)*G^t ≤ (P*Q)*S^t

instance (A B D P Q x y z R T H t L : ℕ) :
    Decidable (seed A B D P Q x y z R T H t L) := by
  unfold seed
  dsimp only
  infer_instance

private theorem main_term {x y z R A D r s : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < D)
    (hR : (x+(y+z))^(x+(y+z)) ≤ x^x*(y+z)^(y+z)*R) (hs : s ≤ 1) :
    D^(y*r+s+z*r+1) * (x*r+(y*r+s)+z*r+1).choose (x*r) * A^(x*r) ≤
      ((x+(y+z))^2*D^2) * (A^x*D^(y+z)*R)^r := by
  rw [show y*r+s+z*r+1 = (y+z)*r+(s+1) by ring,
    show x*r+(y*r+s)+z*r+1 = (x+(y+z))*r+(s+1) by ring, pow_add D]
  have h := count_bound hx (by omega : 0 < y+z) hR r (s+1)
  have h1 : D^(s+1) ≤ D^2 := Nat.pow_le_pow_right hd (by omega)
  have h2 : (x+(y+z))^(s+1) ≤ (x+(y+z))^2 := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ D^((y+z)*r) * D^2 * ((x+(y+z))^2 * R^r) * A^(x*r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1)
        (h.trans (Nat.mul_le_mul_right _ h2)))
    _ = _ := by rw [pow_mul D, pow_mul A, mul_pow, mul_pow]; ring

private theorem error_term {x y z T A B r s : ℕ} (hy : 0 < y) (hz : 0 < z) (hb : 0 < B)
    (hT : (z+y)^(z+y) ≤ z^z*y^y*T) (hs : s ≤ 1) :
    33 * (y*r+s+z*r).choose (z*r) * A^(x*r+z*r+1) * B^(y*r+s) ≤
      (33*(z+y)*A*B) * (A^(x+z)*B^y*T)^r := by
  rw [show y*r+s+z*r = (z+y)*r+s by ring, show x*r+z*r+1 = (x+z)*r+1 by ring, pow_add B]
  have h := count_bound hz hy hT r s
  have h1 : (z+y)^s ≤ z+y := (Nat.pow_le_pow_right (by omega) hs).trans_eq (pow_one _)
  have h2 : B^s ≤ B := (Nat.pow_le_pow_right hb hs).trans_eq (pow_one _)
  calc
    _ ≤ 33 * ((z+y) * T^r) * A^((x+z)*r+1) * (B^(y*r)*B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (h.trans (Nat.mul_le_mul_right _ h1)))) (Nat.mul_le_mul_left _ h2)
    _ = _ := by rw [pow_succ, pow_mul A, pow_mul B, mul_pow, mul_pow]; ring

private theorem cost {C F H E G S W r t Y : ℕ} (hw : 0 < W) (he : 0 < E)
    (hC : 2*C ≤ W*H) (hF : 2*F*G^t ≤ W*S^t) (hE : E*H ≤ S) (hG : G ≤ S)
    (hrt : t ≤ r) (hy : Y*H < H^r) :
    C*E^r*Y + F*G^r < W*S^r := by
  have hm : 2*(C*E^r*Y) < W*S^r := by
    calc
      _ = (2*C)*(E^r*Y) := by ring
      _ ≤ (W*H)*(E^r*Y) := Nat.mul_le_mul_right _ hC
      _ = (W*E^r)*(Y*H) := by ring
      _ < (W*E^r)*H^r := Nat.mul_lt_mul_of_pos_left hy (by positivity)
      _ = W*(E*H)^r := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE _)
  have hf : 2*(F*G^r) ≤ W*S^r := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hrt
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hF (Nat.pow_le_pow_left hG _)
  omega

theorem not_both {A B D P Q x y z R T H t L n X Y : ℕ} (h : seed A B D P Q x y z R T H t L)
    (hn : H^t ≤ n) (hy : 0 < Y) (hyn : Y ≤ n) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hpx : P^((x+z)*(Nat.log H n+2)+1) ∣ X)
    (hqy : Q^((x+y)*(Nat.log H n+2)+2) ∣ Y) : False := by
  obtain ⟨hboost,ht,ha,hb,hd,hpa,hqb,hx,hy0,hz,hr0,hh,hR,hT,hE,hG,hc,hf⟩ := h
  let r := Nat.log H n+2
  have hrt : t ≤ r := (Nat.le_log_of_pow_le hh hn).trans (by unfold r; omega)
  have hn' : Y*H < H^r := by
    unfold r
    rw [pow_succ H (Nat.log H n+1)]
    exact Nat.mul_lt_mul_of_pos_right (hyn.trans_lt (Nat.lt_pow_succ_log_self hh n)) (by omega)
  have hpar : (-1 : ℤ)^(y*r) = 1 ∨ (-1 : ℤ)^(y*r) = -1 := by
    have hsq : ((-1 : ℤ)^(y*r))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.mp hsq
  have hs : ∃ s : ℕ, s ≤ 1 ∧ 0 ≤ (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ∧
      (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ≤ 33 := by
    rcases hpar with he | he <;> rcases Nat.le_total X Y with h | h
    · exact ⟨0, by decide, by rw [Nat.add_zero, he, one_mul]; omega,
        by rw [Nat.add_zero, he, one_mul]; omega⟩
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_succ, he]; simp only [one_mul, neg_one_mul]; omega
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_succ, he]; simp only [neg_mul_neg, one_mul]; omega
    · exact ⟨0, by decide, by rw [Nat.add_zero, he, neg_one_mul]; omega,
        by rw [Nat.add_zero, he, neg_one_mul]; omega⟩
  obtain ⟨s,hs,hsgn⟩ := hs
  have hp := Nat.pos_of_dvd_of_pos hpa (by omega : 0 < A)
  have hq := Nat.pos_of_dvd_of_pos hqb hb
  have hq' : x*r+(y*r+s)+1 ≤ (x+y)*(Nat.log H n+2)+2 := by
    change x*r+(y*r+s)+1 ≤ (x+y)*r+2
    rw [add_mul]; omega
  have hp' : P^(x*r+z*r+1) ∣ X := by rw [← add_mul]; exact hpx
  have hcommon := common_of_boost hboost (ht.trans hrt) hs (A : ℤ) B D
  have he := boosted_bound hcommon ha hb hd hpa hqb hp' ((pow_dvd_pow Q hq').trans hqy) hy hsgn
  have ha' : 0 < A := by omega
  have hl : (P*Q)*(P^(x+z)*Q^(x+y)*L)^r ≤ P^(x*r+z*r+1)*Q^(x*r+(y*r+s)+1)*L^r := by
    rw [mul_pow _ L, ← mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      _ = P^(x*r+z*r+1)*Q^(x*r+y*r+1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, add_mul, add_mul, pow_succ P, pow_succ Q]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
  have hu := Nat.add_le_add (Nat.mul_le_mul_right Y (main_term (A := A) (r := r) hx hy0 hd hR hs))
    (error_term (A := A) (x := x) (r := r) hy0 hz hb hT hs)
  exact (not_lt_of_ge (hl.trans (he.trans hu)))
    (cost (Nat.mul_pos hp hq) (by positivity) hc hf hE hG hrt hn')

end Erdos699.Pade.Slot
