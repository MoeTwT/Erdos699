module

public import Erdos699.SevenRatioGrowth
public import Erdos699.TenSeries

/-!
# A common divisor for three Padé forms

Use the third form at (B,A) as well as the two endpoint forms.
If a prime power divides both a power of D = A−B and the difference
of the two arguments, it contributes to the lower bound alongside
the relatively prime factors at A and B.
-/

@[expose] public section
namespace Erdos699.Pade.Progression
open Asym Finset

def all_forms (x y z M : ℕ) (A B D : ℤ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧ c*M ≤ d ∧
    (d : ℤ) ∣ c * R (y+1) (x+1) (z+1) B (-D) ∧
    (d : ℤ) ∣ c * R (z+1) (x+1) (y+1) A D ∧
    (d : ℤ) ∣ c * R (x+1) (y+1) (z+1) B A

private theorem combine {P Q T d : ℕ} {W : ℤ}
    (h : Nat.Coprime (P*Q) T)
    (h₁ : (P : ℤ) * Q * d ∣ W) (h₂ : (T : ℤ) * d ∣ W) :
    (P : ℤ) * Q * T * d ∣ W := by
  have h₁' : P*Q*d ∣ W.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h₁
  have h₂' : T*d ∣ W.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h₂
  have hb : P*Q*T*d ∣ W.natAbs := by
    rcases eq_or_ne d 0 with rfl|hd
    · simpa using h₂'
    obtain ⟨k,hk⟩ := (dvd_mul_left d (P*Q)).trans h₁'
    rw [hk, mul_comm d] at h₁' h₂' ⊢
    exact mul_dvd_mul_right (h.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd) h₁')
      (Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hd) h₂')) _
  exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hb)

theorem lower {A B D P Q X Y x y z M T δ : ℕ}
    (hcom : all_forms x y z M A B D)
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) (hpa : P ∣ A^(x+z+1)) (hqb : Q ∣ B^(x+y+1))
    (hpx : P ∣ X) (hqy : Q ∣ Y) (hy : 0 < Y)
    (ht : T ∣ D^(y+z+1)) (htg : (T : ℤ) ∣ (Y : ℤ) - X) (hcop : Nat.Coprime (P*Q) T)
    (hsgn : 0 ≤ (-1 : ℤ)^y * ((Y : ℤ) - X) ∧ (-1 : ℤ)^y * ((Y : ℤ) - X) ≤ (δ : ℤ)) :
    (P : ℤ) * (Q : ℤ) * T * M ≤
      ((D : ℤ)^(y+z+1) * R (x+1) (y+1) (z+1) B A) * Y +
      (δ : ℤ) * ((B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D) := by
  let F := R (y+1) (x+1) (z+1) B (-(D : ℤ))
  let G := (B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D
  let E := (D : ℤ)^(y+z+1) * R (x+1) (y+1) (z+1) B A
  let σ := (-1 : ℤ)^y
  let Δ := σ * ((Y : ℤ) - X)
  have hΔ : 0 ≤ Δ ∧ Δ ≤ (δ : ℤ) := hsgn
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
  obtain ⟨c,d,hc,hcd,hF,hG,hR⟩ := hcom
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
  have hdivT : (T : ℤ) * d ∣ (c : ℤ) * W := by
    unfold W
    rw [mul_add]
    apply dvd_add
    · unfold E
      rw [show (c : ℤ) * (D^(y+z+1)*R (x+1) (y+1) (z+1) B A * Y) =
        (D^(y+z+1) * (c * R (x+1) (y+1) (z+1) B A)) * Y by ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (by exact_mod_cast ht) hR) _
    · unfold G
      rw [show (c : ℤ) * ((B : ℤ)^(x+y+1) * R (z+1) (x+1) (y+1) A D * Δ) =
        (Δ * (c * R (z+1) (x+1) (y+1) A D)) * B^(x+y+1) by ring]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_right htg _) hG) _
  have hboth := combine hcop hdiv hdivT
  have hl : (P : ℤ) * (Q : ℤ) * T * M ≤ W := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ = ((P : ℤ) * Q * T) * (c*M) := by ring
      _ ≤ ((P : ℤ) * Q * T) * d := by gcongr
      _ ≤ _ := Int.le_of_dvd (mul_pos hc' hwp) hboth
  apply hl.trans
  unfold W E G
  rw [mul_comm (δ : ℤ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ.2 hg.le)

open FloorRatio

theorem common {A B : List ℕ} {x y z L t r s : ℕ} (ht : test x y z A B = true)
    (hu : test z y x A B = true)
    (hg : ratio A B y L t) (hr : t ≤ r) (hs : s ≤ 1) (a b d : ℤ) :
    all_forms (x*r) (y*r+s) (z*r) (L^r) a b d := by
  refine ⟨fact B r * (y*r+1), fact A r, Nat.mul_pos (fact_pos _ _) (by omega),
    ratio_bound hg hr, form_dvd ht hs (.inl ⟨rfl,rfl⟩) b (-d),
    form_dvd ht hs (.inr ⟨rfl,rfl⟩) a d, ?_⟩
  rw [R, Finset.mul_sum]
  apply dvd_sum
  intro w hw
  rw [← mul_assoc, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  have hd := coefficient_dvd (r:=r) (i:=w.2) (j:=w.1) (m:=y*r+s) hu hs
    (Or.inr ⟨by rw [Nat.add_comm,mem_antidiagonal.mp hw],rfl⟩)
  rw [Nat.mul_comm ((z*r+1).multichoose w.2)] at hd
  exact_mod_cast hd



def seed (A B D U V T x y z M N E G H L : ℕ) : Prop :=
  let S := U*V*T*L
  A = B+D ∧ 0 < B ∧ 0 < D ∧ A < M ∧ A < N ∧ 0 < E ∧ 1 < H ∧
  U ∣ A^(x+z) ∧ V ∣ B^(x+y) ∧ T ∣ D^(y+z) ∧ Nat.Coprime (A*B) T ∧
  D^(y+z)*M^(x+y+z) ≤ ((M-A)^y*(M-B)^z)*E ∧
  B^(x+y)*N^(z+x+y) ≤ ((N-D)^x*(N-A)^y)*G ∧
  E*H^2 ≤ S ∧ G*H ≤ S ∧
  2*(D^2*M^3) ≤ A*B*H^2 ∧ 2*(4*(B^2*N^3)) ≤ A*B*H

instance (A B D U V T x y z M N E G H L : ℕ) :
    Decidable (seed A B D U V T x y z M N E G H L) := by
  unfold seed
  dsimp only
  infer_instance

private theorem half {C E W H S r Y : ℕ} (hC : 2*C ≤ W*H) (hE : E*H ≤ S)
    (h : Y*H ≤ H^r) : 2*(C*E^r*Y) ≤ W*S^r := by
  calc
    _ = (2*C)*(E^r*Y) := by ring
    _ ≤ (W*H)*(E^r*Y) := Nat.mul_le_mul_right _ hC
    _ = (W*E^r)*(Y*H) := by ring
    _ ≤ (W*E^r)*H^r := Nat.mul_le_mul_left _ h
    _ = W*(E*H)^r := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE _)

theorem not_all {A B D U V T x y z M N E G H L t n X Y : ℕ}
    (h : seed A B D U V T x y z M N E G H L)
    (hcom : ∀ k s : ℕ, t ≤ k → s ≤ 1 →
      all_forms (x*k) (y*k+s) (z*k) (L^k) (A : ℤ) B D)
    (hn : H^t ≤ n) (hy : 0 < Y) (hyn : Y ≤ n^2)
    (hxy : X ≤ Y + 4*n) (hyx : Y ≤ X + 4*n)
    (hpx : A * U^(Nat.log H n+2) ∣ X)
    (hqy : B * V^(Nat.log H n+2) ∣ Y)
    (hgap : (↑(T^(Nat.log H n+2)) : ℤ) ∣ (Y:ℤ)-X) : False := by
  obtain ⟨ha,hb,hd,hM,hN,he0,hh,hU,hV,hW,hcop,hR,hT,hE,hG,hc,hf⟩ := h
  let r := Nat.log H n+2
  have hrt : t ≤ r := (Nat.le_log_of_pow_le hh hn).trans (by unfold r; omega)
  have hn' : n*H < H^r := by
    unfold r
    rw [pow_succ H (Nat.log H n+1)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self hh n) (by omega)
  have hpar : (-1 : ℤ)^(y*r) = 1 ∨ (-1 : ℤ)^(y*r) = -1 := by
    have hsq : ((-1 : ℤ)^(y*r))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.mp hsq
  have hs : ∃ s : ℕ, s ≤ 1 ∧ 0 ≤ (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ∧
      (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ≤ ↑(4*n : ℕ) := by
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
  have hpa' : A*U^r ∣ A^(x*r+z*r+1) := by
    rw [← add_mul, pow_succ' A, pow_mul A]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hU _)
  have hqb' : B*V^r ∣ B^(x*r+(y*r+s)+1) := by
    apply dvd_trans _ (pow_dvd_pow B (show (x+y)*r+1 ≤ x*r+(y*r+s)+1 by rw [add_mul]; omega))
    rw [pow_succ' B, pow_mul B]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hV _)
  have hdv : T^r ∣ D^(y*r+s+z*r+1) := by
    apply (pow_dvd_pow_of_dvd hW r).trans
    rw [← pow_mul, add_mul]
    exact pow_dvd_pow _ (by omega)
  have hcp : Nat.Coprime (A*U^r*(B*V^r)) (T^r) := by
    obtain ⟨hA,hB⟩ := Nat.coprime_mul_iff_left.mp hcop
    exact ((hA.pow _ _).of_dvd_left hpa').mul_left ((hB.pow _ _).of_dvd_left hqb')
  have he := lower (hcom r s hrt hs) ha hb hd hpa' hqb' hpx hqy hy hdv hgap hcp hsgn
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
  have hmain := Ten.form_bound (e := s) (f := 0) (r := r) hb' ha' (by omega) (by omega)
    hd' (by omega) hE'
  have herr := Ten.form_bound (e := 0) (f := s) (r := r) ha' hd' (by omega) (by omega)
    hb' (by omega) hG'
  simp only [Nat.add_zero, show y*r+z*r+s = y*r+s+z*r by omega] at hmain
  simp only [Nat.add_zero, show x*r+y*r+s = x*r+(y*r+s) by omega] at herr
  have hsize : (A*U^r)*(B*V^r)*T^r*L^r ≤
      (D^2*M^3)*E^r*Y + (4*n)*((B^2*N^3)*G^r) := by
    have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_right hmain (by positivity))
      (mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℤ) ≤ ↑(4*n : ℕ))))
    exact_mod_cast hu
  have hl : (A*B)*(U*V*T*L)^r = (A*U^r)*(B*V^r)*T^r*L^r := by
    simp only [mul_pow]
    ac_rfl
  have hsq : Y*H^2 < (H^2)^r := by
    apply (Nat.mul_le_mul_right _ hyn).trans_lt
    rw [← mul_pow, ← pow_mul, Nat.mul_comm 2 r, pow_mul]
    exact Nat.pow_lt_pow_left hn' (by decide)
  have h₁ : 2*((D^2*M^3)*E^r*Y) < A*B*(U*V*T*L)^r := by
    have hap : 0 < A := by omega
    calc
      _ = (2*(D^2*M^3))*(E^r*Y) := by ring
      _ ≤ (A*B*H^2)*(E^r*Y) := Nat.mul_le_mul_right _ hc
      _ = (A*B*E^r)*(Y*H^2) := by ring
      _ < (A*B*E^r)*(H^2)^r := Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      _ = A*B*(E*H^2)^r := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE _)
  have h₂ := half hf hG hn'.le
  rw [show 4*(B^2*N^3)*G^r*n = 4*n*(B^2*N^3*G^r) by ring] at h₂
  have := hl.trans_le hsize
  omega

end Erdos699.Pade.Progression
