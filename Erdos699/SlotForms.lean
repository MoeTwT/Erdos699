module

public import Erdos699.SlotDivisor

/-!
# Separation after removing a common coefficient factor
-/

@[expose] public section
namespace Erdos699.Pade.Slot
open Asym

def boost (x y z L : ℕ) : Prop :=
  L = 1 ∨ (x = 2 ∧ y = 8 ∧ z = 8 ∧ L = 5) ∨ (x = 4 ∧ y = 7 ∧ z = 7 ∧ L = 7)

instance (x y z L : ℕ) : Decidable (boost x y z L) := by unfold boost; infer_instance

def common (x y z M : ℕ) (A B D : ℤ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧ c*M ≤ d ∧
    (d : ℤ) ∣ c * R (y+1) (x+1) (z+1) B (-D) ∧
    (d : ℤ) ∣ c * R (z+1) (x+1) (y+1) A D

private theorem common_aux {U V L r s : ℕ} (hs : s ≤ 1)
    (h : ((2*U).choose U * (V+1)) * L^r ≤ (U+V).choose U) (A B D : ℤ) :
    common (2*U) (V+s) V (L^r) A B D := by
  refine ⟨(2*U).choose U * (V+1), (U+V).choose U,
    Nat.mul_pos (Nat.choose_pos (by omega)) (by omega), h, ?_, ?_⟩
  · exact form_dvd (by omega) (by omega) le_rfl (by omega) B (-D)
  · exact form_dvd le_rfl (by omega) (by omega) (by omega) A D

theorem common_of_boost {x y z L r s : ℕ} (h : boost x y z L) (hr : 160 ≤ r)
    (hs : s ≤ 1) (A B D : ℤ) :
    common (x*r) (y*r+s) (z*r) (L^r) A B D := by
  rcases h with rfl | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨1,1,by decide,by simp,by simp,by simp⟩
  · simpa only [one_mul] using common_aux hs (ratio5 hr) A B D
  · simpa only [show 2*(2*r) = 4*r by omega] using common_aux hs (ratio7 hr) A B D

theorem boosted_bound {A B D P Q X Y x y z M : ℕ}
    (hcom : common x y z M A B D)
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hpx : P^(x+z+1) ∣ X) (hqy : Q^(x+y+1) ∣ Y) (hy : 0 < Y)
    (hsgn : 0 ≤ (-1 : ℤ)^y * ((Y : ℤ) - X) ∧ (-1 : ℤ)^y * ((Y : ℤ) - X) ≤ 33) :
    P^(x+z+1) * Q^(x+y+1) * M ≤
      D^(y+z+1) * (x+y+z+1).choose x * A^x * Y +
      33 * (y+z).choose z * A^(x+z+1) * B^y := by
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
  have hGmax : G ≤ ((y+z).choose z : ℤ) * (A : ℤ)^(x+z+1) * (B : ℤ)^y :=
    second_bound x y z he hb' hd'
  have hEmax : E ≤ (D : ℤ)^(y+z+1) * (((x+y+z+1).choose x : ℤ) * (A : ℤ)^x) :=
    mul_le_mul_of_nonneg_left (first_bound _ _ _ hb' (by omega)) (by positivity)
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
  have hdiv : ((P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1)) * d ∣ (c : ℤ) * W := by
    rw [hw, mul_left_comm, mul_sub]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · rw [show (c : ℤ) * (A^(x+z+1) * F * Y) = (A^(x+z+1) * (Y : ℤ)) * (c * F) by ring]
      exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by exact_mod_cast hpa) _)
        (by exact_mod_cast hqy)) hF
    · rw [show (c : ℤ) * (G * X) = (X * (B : ℤ)^(x+y+1)) *
          (c * R (z+1) (x+1) (y+1) A D) by unfold G; ring]
      exact mul_dvd_mul (mul_dvd_mul (by exact_mod_cast hpx)
        (pow_dvd_pow_of_dvd (by exact_mod_cast hqb) _)) hG
  have hl : (P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1) * M ≤ W := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ = ((P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1)) * (c*M) := by ring
      _ ≤ ((P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1)) * d := by gcongr
      _ ≤ _ := Int.le_of_dvd (mul_pos hc' hwp) hdiv
  have hbound : (P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1) * M ≤
      (D : ℤ)^(y+z+1) * (x+y+z+1).choose x * (A : ℤ)^x * Y +
      33 * ((y+z).choose z : ℤ) * (A : ℤ)^(x+z+1) * (B : ℤ)^y := by
    calc
      _ ≤ W := hl
      _ ≤ (D : ℤ)^(y+z+1) * (((x+y+z+1).choose x : ℤ) * (A : ℤ)^x) * Y +
          (((y+z).choose z : ℤ) * (A : ℤ)^(x+z+1) * (B : ℤ)^y) * 33 := by
        unfold W
        have := hΔ.1
        have := hΔ.2
        gcongr
      _ = _ := by ring
  exact_mod_cast hbound

end Erdos699.Pade.Slot
