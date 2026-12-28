module

public import Erdos699.EightAbsBase

/-!
# Degree savings in the Taylor coefficients of a quadratic family

For the coefficient of order i, each surviving monomial loses i powers
of the base point. The same saving holds for the full family if the degree
bounds account for one or two powers of the larger row.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Abs Finset Polynomial

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem jet_bound_save {P : ℤ[X]} {d H x X₀ : ℕ} (i : ℕ) (hd : P.natDegree ≤ d)
    (ha : ∀ j, (P.coeff j).natAbs ≤ 2^H) (hx : x ≤ X₀) (hx₀ : 0 < X₀) :
    (jet P x i).natAbs ≤ 2^(2*d+H) * X₀^(d-i) := by
  rw [jet_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ range (P.natDegree+1)) :
      ((j.choose i : ℤ) * P.coeff j * (x:ℤ)^(j-i)).natAbs ≤ 2^d * 2^H * X₀^(d-i) := by
    have hjd := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hd
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) hjd)) (ha j))
      ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hx₀ (Nat.sub_le_sub_right hjd i)))
  refine (Finset.sum_le_sum h).trans ?_
  rw [sum_const, card_range, smul_eq_mul]
  have hc : P.natDegree+1 ≤ 2^d := (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [show 2*d+H = d+(d+H) by omega, pow_add, pow_add, mul_assoc, mul_assoc, mul_assoc]

theorem raw_height_save {n m u d H : ℕ} (hn : 0 < n) (hum : m ≤ n^u) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ d) (hB : B.natDegree + u ≤ d) (hD : D.natDegree + 2*u ≤ d)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^H)
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^H)
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^H) (i : ℕ) :
    (jet (form A B D m) n i).natAbs ≤ 2^(2+(2*d+H)) * n^(d-i) := by
  have one {P : ℤ[X]} {k : ℕ} (hk : P.natDegree + u*k ≤ d)
      (hp : ∀ j, (P.coeff j).natAbs ≤ 2^H) :
      m^k * (jet P n i).natAbs ≤ 2^(2*d+H) * n^(d-i) := by
    by_cases hi : i ≤ P.natDegree
    · refine (Nat.mul_le_mul (Nat.pow_le_pow_left hum k)
        (jet_bound_save i le_rfl hp le_rfl hn)).trans ?_
      rw [mul_left_comm, ← pow_mul, ← pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right hn (by omega))
    · have hz : jet P n i = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)
      rw [hz, Int.natAbs_zero, mul_zero]
      exact Nat.zero_le _
  have h1 := one (k:=0) (P:=A) (by omega) ha
  have h2 := one (k:=1) (P:=B) (by omega) hb
  have h3 := one (k:=2) (P:=D) (by omega) hd
  rw [pow_zero,one_mul] at h1
  rw [pow_one] at h2
  rw [jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans ?_
  rw [pow_add (2:ℕ) 2 (2*d+H), mul_assoc]
  omega

theorem scale_save {x n H d E T S : ℕ} (hx : 1 < x) (hn : x^E ≤ n)
    (hs : H*T < E*S) : (x^H * n^d)^T < n^(T*d+S) := by
  have hn0 : 0 < n := (Nat.pow_pos (Nat.zero_lt_of_lt hx)).trans_le hn
  have hh : (x^H)^T < n^S := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn S)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right hx hs
  rw [mul_pow, mul_comm, ← pow_mul, Nat.mul_comm d T, pow_add]
  exact Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos hn0)

theorem height_save_of_scale {n m h c δ e H : ℕ} (he : 100000000 ≤ e)
    (hH : H ≤ 100000) (hn : 2^e ≤ n) (hh : h ≤ 19) (hc : c ≤ 25)
    (hδ : 1002 ≤ δ)
    (hum : m < n^(h+1)) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ 2*h+2+c) (hB : B.natDegree ≤ h+1+c) (hD : D.natDegree ≤ c)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^H)
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^H)
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^H) (i : ℕ) :
    (jet (form A B D m) n i).natAbs^1000000 < n^(1000000*(2*h+2+c-i)+δ) := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  refine (Nat.pow_le_pow_left (raw_height_save hn0 hum.le hA (B:=B) (D:=D)
    (by clear * - hB; omega) (by clear * - hD; omega) ha hb hd i) _).trans_lt ?_
  exact scale_save (by decide : 1 < (2:ℕ)) hn (by
    clear * - hh hc hH he hδ
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul he hδ)
    omega)

theorem height_save_with {n m h c δ : ℕ} (hn : 2^100000000 ≤ n) (hh : h ≤ 19) (hc : c ≤ 25)
    (hδ : 1002 ≤ δ)
    (hum : m < n^(h+1)) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ 2*h+2+c) (hB : B.natDegree ≤ h+1+c) (hD : D.natDegree ≤ c)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^100000)
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^100000)
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^100000) (i : ℕ) :
    (jet (form A B D m) n i).natAbs^1000000 < n^(1000000*(2*h+2+c-i)+δ) :=
  height_save_of_scale le_rfl le_rfl hn hh hc hδ hum hA hB hD ha hb hd i

theorem height_save {n m h c : ℕ} (hn : 2^100000000 ≤ n) (hh : h ≤ 19) (hc : c ≤ 25)
    (hum : m < n^(h+1)) {A B D : ℤ[X]}
    (hA : A.natDegree ≤ 2*h+2+c) (hB : B.natDegree ≤ h+1+c) (hD : D.natDegree ≤ c)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^100000)
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^100000)
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^100000) (i : ℕ) :
    (jet (form A B D m) n i).natAbs^1000000 < n^(1000000*(2*h+2+c-i)+100000) :=
  height_save_with hn hh hc (by decide) hum hA hB hD ha hb hd i

end Erdos699.Peaks.Eight.ShortSpan
