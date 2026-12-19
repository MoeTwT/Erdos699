module

public import Erdos699.AsymForm

/-!
# Two integer bounds for the asymmetric forms

The sign is chosen with the middle degree. The binomial coefficient
estimate follows from the indicated term of the binomial theorem.
-/

@[expose] public section
namespace Erdos699.Pade.Asym
open Finset

theorem count_bound {a b R : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hR : (a+b)^(a+b) ≤ a^a*b^b*R) (r s : ℕ) :
    ((a+b)*r+s).choose (a*r) ≤ (a+b)^s * R^r := by
  let d := (a+b)*r+s
  have h : a^(a*r) * b^(d-a*r) * d.choose (a*r) ≤ (a+b)^d := by
    have hw := Finset.single_le_sum
      (s := range (d+1)) (a := a*r) (f := fun t => a^t * b^(d-t) * d.choose t)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by unfold d; rw [add_mul]; omega))
    have he := add_pow a b d
    simp only [Nat.cast_id] at he
    rw [← he] at hw
    exact hw
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < a^(a*r) * b^(d-a*r))
  apply h.trans
  rw [show d-a*r = b*r+s by unfold d; rw [add_mul]; omega]
  unfold d
  rw [pow_add (a+b), pow_mul (a+b)]
  calc
    _ ≤ (a^a*b^b*R)^r * (a+b)^s :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR _)
    _ = a^(a*r) * b^(b*r) * ((a+b)^s * R^r) := by
      rw [mul_pow, mul_pow, pow_mul a, pow_mul b]; ring
    _ ≤ _ := by gcongr; omega

theorem signed_bound {A B D P Q X Y x y z : ℕ}
    (ha : A = B+D) (hb : 0 < B) (hd : 0 < D) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hpx : P^(x+z+1) ∣ X) (hqy : Q^(x+y+1) ∣ Y) (hy : 0 < Y)
    (hsgn : 0 ≤ (-1 : ℤ)^y * ((Y : ℤ) - X) ∧ (-1 : ℤ)^y * ((Y : ℤ) - X) ≤ 33) :
    P^(x+z+1) * Q^(x+y+1) ≤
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
    simpa only [mul_assoc, F, G, σ, E] using identity x y z he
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
  have hdiv : (P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1) ∣ W := by
    rw [hw]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · apply mul_dvd_mul
      · apply dvd_mul_of_dvd_left
        exact pow_dvd_pow_of_dvd (by exact_mod_cast hpa) _
      · exact_mod_cast hqy
    · rw [mul_comm ((P : ℤ)^(x+z+1))]
      apply mul_dvd_mul
      · apply dvd_mul_of_dvd_left
        exact pow_dvd_pow_of_dvd (by exact_mod_cast hqb) _
      · exact_mod_cast hpx
  have hbound : (P : ℤ)^(x+z+1) * (Q : ℤ)^(x+y+1) ≤
      (D : ℤ)^(y+z+1) * (x+y+z+1).choose x * (A : ℤ)^x * Y +
      33 * ((y+z).choose z : ℤ) * (A : ℤ)^(x+z+1) * (B : ℤ)^y := by
    calc
      _ ≤ W := Int.le_of_dvd hwp hdiv
      _ ≤ (D : ℤ)^(y+z+1) * (((x+y+z+1).choose x : ℤ) * (A : ℤ)^x) * Y +
          (((y+z).choose z : ℤ) * (A : ℤ)^(x+z+1) * (B : ℤ)^y) * 33 := by
        unfold W
        have := hΔ.1
        have := hΔ.2
        gcongr
      _ = _ := by ring
  exact_mod_cast hbound

end Erdos699.Pade.Asym
