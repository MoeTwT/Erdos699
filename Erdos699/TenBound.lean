module

public import Erdos699.TenSeries

/-!
# Numerical Padé separation with two generating-function bounds
-/

@[expose] public section
namespace Erdos699.Pade.Ten
open Asym

private theorem lower {A B D P Q X Y x y z M : ℕ}
    (hcom : Slot.common x y z M A B D)
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) (hpa : P ∣ A^(x+z+1)) (hqb : Q ∣ B^(x+y+1))
    (hpx : P ∣ X) (hqy : Q ∣ Y) (hy : 0 < Y)
    (hsgn : 0 ≤ (-1 : ℤ)^y * ((Y : ℤ) - X) ∧ (-1 : ℤ)^y * ((Y : ℤ) - X) ≤ 33) :
    (P : ℤ) * (Q : ℤ) * M ≤
      ((D : ℤ)^(y+z+1) * R (x+1) (y+1) (z+1) B A) * Y +
      33 * ((B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D) := by
  let F := R (y+1) (x+1) (z+1) B (-(D : ℤ))
  let G := (B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D
  let E := (D : ℤ)^(y+z+1) * R (x+1) (y+1) (z+1) B A
  let σ := (-1 : ℤ)^y
  let Δ := σ * ((Y : ℤ) - X)
  have hΔ : 0 ≤ Δ ∧ Δ ≤ 33 := hsgn
  have hb' : 0 < (B : ℤ) := by exact_mod_cast hb
  have hd' : 0 < (D : ℤ) := by exact_mod_cast hd
  have he : (A : ℤ) = (B : ℤ) + D := by exact_mod_cast ha
  have ha' : 0 < (A : ℤ) := by omega
  have hg : 0 < G := mul_pos (by positivity) (R_pos _ _ _ ha' hd')
  have hE : 0 < E := mul_pos (by positivity) (R_pos _ _ _ hb' ha')
  have hi : (A : ℤ)^(x+z+1) * F - G = σ * E := by
    simpa only [mul_assoc, F, G, σ, E] using Asym.identity x y z he
  let W := E * (Y : ℤ) + G * Δ
  have hw : W = σ * ((A : ℤ)^(x+z+1) * F * Y - G * X) := by
    have hσ : σ^2 = 1 := by
      unfold σ
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    unfold W Δ
    calc
      _ = σ * (σ * E) * Y + G * (σ * (Y - (X : ℤ))) := by
        rw [← mul_assoc σ, ← pow_two, hσ, one_mul]
      _ = _ := by rw [← hi]; ring
  have hwp : 0 < W := by
    unfold W
    exact add_pos_of_pos_of_nonneg (by positivity) (by have := hΔ.1; positivity)
  obtain ⟨c,d,hc,hcd,hF,hG⟩ := hcom
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  have hdv : (c : ℤ)*M ≤ d := by exact_mod_cast hcd
  have hdiv : ((P : ℤ) * (Q : ℤ)) * d ∣ (c : ℤ) * W := by
    rw [hw, mul_left_comm, mul_sub]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · rw [show (c : ℤ) * (A^(x+z+1) * F * Y) = (A^(x+z+1) * (Y : ℤ)) * (c * F) by ring]
      exact mul_dvd_mul (mul_dvd_mul (by exact_mod_cast hpa)
        (by exact_mod_cast hqy)) hF
    · rw [show (c : ℤ) * (G * X) = (X * (B : ℤ)^(x+y+1)) *
          (c * R (z+1) (x+1) (y+1) A D) by unfold G; ring]
      exact mul_dvd_mul (mul_dvd_mul (by exact_mod_cast hpx)
        (by exact_mod_cast hqb)) hG
  have hl : (P : ℤ) * (Q : ℤ) * M ≤ W := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ = ((P : ℤ) * (Q : ℤ)) * (c*M) := by ring
      _ ≤ ((P : ℤ) * (Q : ℤ)) * d := by gcongr
      _ ≤ _ := Int.le_of_dvd (mul_pos hc' hwp) hdiv
  apply hl.trans
  unfold W E G
  rw [mul_comm (33 : ℤ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ.2 hg.le)

/-- Retain arbitrary divisors of each block. This also allows a composite
base to use different numbers of copies of its prime factors. -/
def blockSeed (A B D P Q U V x y z M N E G H t L : ℕ) : Prop :=
  let S := U*V*L
  A = B+D ∧ 0 < B ∧ 0 < D ∧ P ∣ A ∧ Q ∣ B ∧
  A < M ∧ A < N ∧ 0 < E ∧ 1 < H ∧
  D^(y+z)*M^(x+y+z) ≤ ((M-A)^y*(M-B)^z)*E ∧
  B^(x+y)*N^(z+x+y) ≤ ((N-D)^x*(N-A)^y)*G ∧
  E*H ≤ S ∧ G ≤ S ∧
  2*(D^2*M^3) ≤ (P*Q)*H ∧
  2*(33*(B^2*N^3))*G^t ≤ (P*Q)*S^t

instance (A B D P Q U V x y z M N E G H t L : ℕ) :
    Decidable (blockSeed A B D P Q U V x y z M N E G H t L) := by
  unfold blockSeed
  dsimp only
  infer_instance

def numericSeed (A B D P Q x y z M N E G H t L : ℕ) : Prop :=
  blockSeed A B D P Q (P^(x+z)) (Q^(x+y)) x y z M N E G H t L

instance (A B D P Q x y z M N E G H t L : ℕ) :
    Decidable (numericSeed A B D P Q x y z M N E G H t L) := by
  unfold numericSeed
  infer_instance

def seed (A B D P Q x y z M N E G H t L : ℕ) : Prop :=
  boost x y z L t ∧ numericSeed A B D P Q x y z M N E G H t L

instance (A B D P Q x y z M N E G H t L : ℕ) :
    Decidable (seed A B D P Q x y z M N E G H t L) := by unfold seed; infer_instance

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

/-- The same separation applies to any proved divisor of both forms. -/
theorem not_both_blocks {A B D P Q U V x y z M N E G H t L n X Y : ℕ}
    (h : blockSeed A B D P Q U V x y z M N E G H t L)
    (hU : U ∣ P^(x+z)) (hV : V ∣ Q^(x+y))
    (hcom : ∀ k s : ℕ, t ≤ k → s ≤ 1 →
      Slot.common (x*k) (y*k+s) (z*k) (L^k) (A : ℤ) B D)
    (hn : H^t ≤ n) (hy : 0 < Y) (hyn : Y ≤ n) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hpx : P * U^(Nat.log H n+2) ∣ X)
    (hqy : Q * V^(Nat.log H n+2) ∣ Y) : False := by
  obtain ⟨ha,hb,hd,hpa,hqb,hM,hN,he0,hh,hR,hT,hE,hG,hc,hf⟩ := h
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
  have hpa' : P*U^r ∣ A^(x*r+z*r+1) := by
    rw [← add_mul, pow_succ' A, pow_mul A]
    exact mul_dvd_mul hpa (pow_dvd_pow_of_dvd (hU.trans (pow_dvd_pow_of_dvd hpa _)) _)
  have hqb' : Q*V^r ∣ B^(x*r+(y*r+s)+1) := by
    apply dvd_trans _ (pow_dvd_pow B (show (x+y)*r+1 ≤ x*r+(y*r+s)+1 by rw [add_mul]; omega))
    rw [pow_succ' B, pow_mul B]
    exact mul_dvd_mul hqb (pow_dvd_pow_of_dvd (hV.trans (pow_dvd_pow_of_dvd hqb _)) _)
  have he := lower (hcom r s hrt hs) ha hb hd hpa' hqb' hpx hqy hy hsgn
  have hb' : 0 < (B : ℤ) := by omega
  have hd' : 0 < (D : ℤ) := by omega
  have ha' : 0 < (A : ℤ) := by omega
  have hE' : (D : ℤ)^(y+z)*(M : ℤ)^(x+y+z) ≤
      (((M : ℤ)-A)^y*((M : ℤ)-B)^z)*E := by
    have hcast := Int.ofNat_le.mpr hR
    push_cast [Nat.cast_sub hM.le, Nat.cast_sub (show B ≤ M by omega)] at hcast
    exact hcast
  have hG' : (B : ℤ)^(x+y)*(N : ℤ)^(z+x+y) ≤
      (((N : ℤ)-D)^x*((N : ℤ)-A)^y)*G := by
    have hcast := Int.ofNat_le.mpr hT
    push_cast [Nat.cast_sub (show D ≤ N by omega), Nat.cast_sub hN.le] at hcast
    exact hcast
  have hmain := form_bound (e := s) (f := 0) (r := r) hb' ha' (by omega) (by omega)
    hd' (by omega) hE'
  have herr := form_bound (e := 0) (f := s) (r := r) ha' hd' (by omega) (by omega)
    hb' (by omega) hG'
  simp only [Nat.add_zero, show y*r+z*r+s = y*r+s+z*r by omega] at hmain
  simp only [Nat.add_zero, show x*r+y*r+s = x*r+(y*r+s) by omega] at herr
  have hsize : (P*U^r)*(Q*V^r)*L^r ≤
      (D^2*M^3)*E^r*Y + (33*(B^2*N^3))*G^r := by
    have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_right hmain (by positivity))
      (mul_le_mul_of_nonneg_left herr (by decide : (0 : ℤ) ≤ 33)))
    rw [← mul_assoc (33 : ℤ)] at hu
    exact_mod_cast hu
  have hl : (P*Q)*(U*V*L)^r = (P*U^r)*(Q*V^r)*L^r := by
    rw [mul_pow, mul_pow]
    ac_rfl
  exact (not_lt_of_ge (hl.trans_le hsize))
    (cost (Nat.mul_pos hp hq) he0 hc hf hE hG hrt hn')

theorem not_both_of_common {A B D P Q x y z M N E G H t L n X Y : ℕ}
    (h : numericSeed A B D P Q x y z M N E G H t L)
    (hcom : ∀ k s : ℕ, t ≤ k → s ≤ 1 →
      Slot.common (x*k) (y*k+s) (z*k) (L^k) (A : ℤ) B D)
    (hn : H^t ≤ n) (hy : 0 < Y) (hyn : Y ≤ n) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hpx : P^((x+z)*(Nat.log H n+2)+1) ∣ X)
    (hqy : Q^((x+y)*(Nat.log H n+2)+2) ∣ Y) : False := by
  refine not_both_blocks (U := P^(x+z)) (V := Q^(x+y)) h (dvd_refl _) (dvd_refl _)
    hcom hn hy hyn hxy hyx ?_ ?_
  · rw [← pow_mul, ← pow_succ']
    exact hpx
  · rw [← pow_mul, ← pow_succ']
    exact (pow_dvd_pow Q (by omega : (x+y)*(Nat.log H n+2)+1 ≤ (x+y)*(Nat.log H n+2)+2)).trans hqy

theorem not_both {A B D P Q x y z M N E G H t L n X Y : ℕ} (h : seed A B D P Q x y z M N E G H t L)
    (hn : H^t ≤ n) (hy : 0 < Y) (hyn : Y ≤ n) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hpx : P^((x+z)*(Nat.log H n+2)+1) ∣ X)
    (hqy : Q^((x+y)*(Nat.log H n+2)+2) ∣ Y) : False := by
  exact not_both_of_common h.2 (fun _ _ hr hs => common h.1 hr hs _ _ _)
    hn hy hyn hxy hyx hpx hqy

end Erdos699.Pade.Ten
