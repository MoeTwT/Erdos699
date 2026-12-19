module

public import Erdos699.PadeDivisor

/-!
# A sharper height for the Padé forms

The factor four in the scaled numerator gives an integer version of
the growth bound (27/4)^k. The common divisor from the carries is
removed before bounding the signed difference.
-/

@[expose] public section
namespace Erdos699.Pade.Sharp
open Finset

private theorem Rb0 (a c : ℕ) (X Y : ℤ) :
    R (a+1) 0 c X Y = (c.multichoose a : ℤ) * X^a := by
  cases a with
  | zero => simp [R]
  | succ a => simp [R, Finset.Nat.sum_antidiagonal_succ]

private theorem Rb (a b c : ℕ) (X Y : ℤ) :
    R (a+1) (b+1) c X Y = R (a+1) b c X Y + Y * R a (b+1) c X Y := by
  cases a with
  | zero => simp [R]
  | succ a =>
    simp only [R, Finset.Nat.sum_antidiagonal_succ, Nat.multichoose_zero_right,
      Nat.multichoose_succ_succ, Nat.cast_add, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    rw [pow_succ]
    ring

private theorem total (a b c : ℕ) :
    R (a+1) b c 1 1 = ((b+c).multichoose a : ℤ) := by
  induction a generalizing b with
  | zero => simp [R]
  | succ a ih =>
    induction b with
    | zero => rw [Rb0]; simp
    | succ b ib =>
      rw [Rb, ib, ih, show b+1+c = b+c+1 by omega, Nat.multichoose_succ_succ]
      push_cast
      ring

private theorem count_bound (k : ℕ) : 4^k * (3*k+1).choose k ≤ 2 * 27^k := by
  have hb : 2^(3*k+1-k) * (3*k+1).choose k ≤ 3^(3*k+1) := by
    have h := Finset.single_le_sum
      (f := fun a => 1^a * 2^(3*k+1-a) * (3*k+1).choose a)
      (s := range (3*k+1+1)) (a := k) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have ha := add_pow (1 : ℕ) 2 (3*k+1)
    simp only [Nat.cast_id] at ha
    rw [← ha] at h
    simpa using h
  rw [show 3*k+1-k = 2*k+1 by omega, pow_succ, pow_mul, pow_succ 3, pow_mul] at hb
  change 4^k * 2 * _ ≤ 27^k * 3 at hb
  rw [mul_right_comm] at hb
  omega

theorem form_bound_scaled (k : ℕ) {X Y A : ℤ} (hx : 0 < X) (hy : 0 < Y)
    (hxa : X ≤ A) (hya : Y ≤ A) : 4^k * form k X Y ≤ 2 * (27*A)^k := by
  have ha : 0 < A := hx.trans_le hxa
  have h : form k X Y ≤ R (k+1) (k+1) (k+1) 1 1 * A^k := by
    unfold form
    rw [R, R, Finset.sum_mul]
    apply sum_le_sum
    intro z hz
    have he : z.1 + z.2 = k := mem_antidiagonal.mp hz
    simp only [one_pow, mul_one, mul_assoc]
    have hb : Y^z.1 * X^z.2 ≤ A^k := by
      rw [← he, pow_add]
      gcongr
    gcongr
  rw [total, Nat.multichoose_eq, show k+1+(k+1)+k-1 = 3*k+1 by omega] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℤ) ≤ 4^k)).trans
  rw [← mul_assoc, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_bound k) (by positivity)

theorem signed_bound {A B P Q X Y k r : ℕ}
    (hk : k = 4*r ∨ k = 4*r+1) (hr : 80 ≤ r)
    (ha : A = B+1) (hb : 0 < B) (hpa : P ∣ A) (hqb : Q ∣ B)
    (hpx : P^(2*k+1) ∣ X) (hqy : Q^(2*k+1) ∣ Y) (hy : 0 < Y)
    (hsgn : 0 ≤ (-1 : ℤ)^k * ((Y : ℤ) - X) ∧ (-1 : ℤ)^k * ((Y : ℤ) - X) ≤ 33) :
    (P*Q)^(2*k+1) * 6^r * 4^k ≤ (Y + 33 * B^(2*k+1)) * (2 * (27*A)^k) := by
  let N := 2*k+1
  let F := form k B (-1)
  let G := form k A 1
  let E := form k B A
  let σ := (-1 : ℤ)^k
  let Δ := σ * ((Y : ℤ) - X)
  have hΔ : 0 ≤ Δ ∧ Δ ≤ 33 := hsgn
  have hn : 0 < (B : ℤ) := by exact_mod_cast hb
  have he : (A : ℤ) = (B : ℤ) + 1 := by exact_mod_cast ha
  have ha' : 0 < (A : ℤ) := by omega
  have hg : 0 < G := form_pos k ha' one_pos
  have hE : 0 < E := form_pos k hn ha'
  have hGmax : 4^k * G ≤ 2 * (27*(A : ℤ))^k := form_bound_scaled k ha' one_pos le_rfl (by omega)
  have hEmax : 4^k * E ≤ 2 * (27*(A : ℤ))^k := form_bound_scaled k hn ha' (by omega) le_rfl
  have hi : (A : ℤ)^N * F - (B : ℤ)^N * G = σ * E := by
    simpa only [one_pow, mul_one] using identity k he
  let W := E * (Y : ℤ) + (B : ℤ)^N * G * Δ
  have hw : W = σ * ((A : ℤ)^N * F * Y - (B : ℤ)^N * G * X) := by
    have hσ : σ^2 = 1 := by
      unfold σ
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    unfold W Δ
    calc
      _ = σ * (σ * E) * Y + (B : ℤ)^N * G * (σ * (Y - (X : ℤ))) := by
        rw [← mul_assoc σ, ← pow_two, hσ, one_mul]
      _ = _ := by rw [← hi]; ring
  have hwp : 0 < W := by
    unfold W
    exact add_pos_of_pos_of_nonneg (by positivity) (by have := hΔ.1; positivity)
  let c := (3*r).choose r * (4*r+1)
  let d := (6*r).choose (2*r)
  have hc : 0 < c := Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  have hf : (d : ℤ) ∣ c * F := form_dvd hk _ _
  have hg' : (d : ℤ) ∣ c * G := form_dvd hk _ _
  have hd : ((P : ℤ) * Q)^N * d ∣ (c : ℤ) * W := by
    rw [hw, mul_left_comm, mul_sub, mul_pow]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · rw [show (c : ℤ) * (A^N * F * Y) = (A^N * (Y : ℤ)) * (c * F) by ring]
      exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by exact_mod_cast hpa) _)
        (by exact_mod_cast hqy)) hf
    · rw [show (c : ℤ) * (B^N * G * X) = (X * (B : ℤ)^N) * (c * G) by ring]
      exact mul_dvd_mul (mul_dvd_mul (by exact_mod_cast hpx)
        (pow_dvd_pow_of_dvd (by exact_mod_cast hqb) _)) hg'
  have hW : 4^k * W ≤ ((Y : ℤ) + 33 * (B : ℤ)^N) * (2 * (27*(A : ℤ))^k) := by
    calc
      _ = (4^k * E) * Y + (B : ℤ)^N * (4^k * G) * Δ := by unfold W; ring
      _ ≤ (2 * (27*(A : ℤ))^k) * Y + (B : ℤ)^N * (2 * (27*(A : ℤ))^k) * 33 := by
        have := hΔ.1
        have := hΔ.2
        gcongr
      _ = _ := by ring
  have hdiv : (c : ℤ) * 6^r ≤ d := by exact_mod_cast divisor_lower hr
  have hbound : ((P : ℤ) * Q)^N * 6^r * 4^k ≤
      ((Y : ℤ) + 33 * (B : ℤ)^N) * (2 * (27*(A : ℤ))^k) := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ = (((P : ℤ) * Q)^N * (c * 6^r)) * 4^k := by ring
      _ ≤ (((P : ℤ) * Q)^N * d) * 4^k := by gcongr
      _ ≤ ((c : ℤ) * W) * 4^k :=
        mul_le_mul_of_nonneg_right (Int.le_of_dvd (mul_pos hc' hwp) hd) (by positivity)
      _ = (c : ℤ) * (4^k * W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW hc'.le
  exact_mod_cast hbound

end Erdos699.Pade.Sharp
