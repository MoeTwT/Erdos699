module

public import Erdos699.EightThreeBudget
public import Erdos699.EightJetSave
public import Erdos699.EightAbsWronskian
import all Erdos699.EightAbsWronskian

/-!
# Upper bound with the larger row as a factor

The three coefficient polynomials have degrees at most d+h, d and d-h-1.
Between n^h and n^(h+1) their three contributions are all bounded by a
common multiple of n^(d-i) m at Taylor order i.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Abs Polynomial

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private theorem raw {h p q d n m i : ℕ} (hs : Schedule h p q d)
    (hn : 0 < n) (hl : n^h ≤ m) (hu : m ≤ n^(h+1)) (hi : i < h/125+3)
    {A B D : ℤ[X]} (hA : A.natDegree ≤ d+h) (hB : B.natDegree ≤ d)
    (hD : D.natDegree ≤ d-h-1)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^(16000*h))
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^(16000*h))
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^(16000*h)) :
    (jet (form A B D m) n i).natAbs ≤ 2^(2+16006*h) * n^(d-i) * m := by
  have hh := hs.bounds
  have hi' : h+1+i ≤ d := by obtain ⟨u,hw⟩ := hs; omega
  have h₁ : (jet A n i).natAbs ≤ 2^(16006*h) * n^(d-i) * m := by
    refine (jet_bound_save i hA ha le_rfl hn).trans ?_
    rw [show d+h-i = d-i+h by omega, pow_add n, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      le_rfl) hl
  have h₂ : m * (jet B n i).natAbs ≤ 2^(16006*h) * n^(d-i) * m := by
    rw [mul_comm m]
    refine Nat.mul_le_mul_right m ((jet_bound_save i hB hb le_rfl hn).trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ : m^2 * (jet D n i).natAbs ≤ 2^(16006*h) * n^(d-i) * m := by
    rw [sq, mul_comm (m*m), ← mul_assoc]
    refine Nat.mul_le_mul_right m ((Nat.mul_le_mul (jet_bound_save i hD hd le_rfl hn) hu).trans ?_)
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right hn (by omega))
  rw [jet_form]
  refine (Int.natAbs_add_le _ _).trans (le_trans
    (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) ?_)
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans ?_
  rw [pow_add (2:ℕ) 2 (16006*h), mul_assoc (2^2), mul_assoc (2^2)]
  omega

theorem height {h p q d n m i e : ℕ} (hs : Schedule h p q d)
    (he : 100000000 ≤ e) (hn : 2^e ≤ n) (hl : n^h ≤ m) (hu : m ≤ n^(h+1)) (hi : i < h/125+3)
    {A B D : ℤ[X]} (hA : A.natDegree ≤ d+h) (hB : B.natDegree ≤ d)
    (hD : D.natDegree ≤ d-h-1)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^(16000*h))
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^(16000*h))
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^(16000*h)) :
    (jet (form A B D m) n i).natAbs^1000000 < n^(1000000*(d-i)+161*h) * m^1000000 := by
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hm0 : 0 < m := (Nat.pow_pos hn0).trans_le hl
  refine (Nat.pow_le_pow_left (raw hs hn0 hl hu hi hA hB hD ha hb hd) _).trans_lt ?_
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (scale_save (by decide : 1 < (2:ℕ)) hn
    (by have := hs.bounds; exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he)))
    (Nat.pow_pos hm0)

private theorem wronskian {h p q d n m e : ℕ} (hs : Schedule h p q d)
    (he : 100000000 ≤ e) (hn : 2^e ≤ n) (hl : n^h ≤ m)
    {A B D : ℤ[X]} (hA : A.natDegree ≤ d+h) (hB : B.natDegree ≤ d)
    (hD : D.natDegree ≤ d-h-1)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^(16000*h))
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^(16000*h))
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^(16000*h))
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^(h/125+3) ∣ form A B D m) : False := by
  have hh := hs.bounds
  have hn0 : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have hH : 16000*h < 2^(16000*h) := Nat.lt_two_pow_self
  have hm' : 2^(16000*h) < m := by
    refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_left hn h).trans hl)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he))
  have hw : ((2^(16000*h))^7)^7 < n^((h/125+3)-1-1) := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn ((h/125+3)-1-1))
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ he))
  exact AbsWronskian.quadratic_impossible hn0 (by omega) hm' hw ⟨by omega,ha⟩
    ⟨by omega,hb⟩ ⟨by omega,hd⟩ hne hdiv

theorem impossible {h p q d n m : ℕ} (hs : Schedule h p q d)
    (hn : 2^100000000 ≤ n) (hl : n^h ≤ m)
    {A B D : ℤ[X]} (hA : A.natDegree ≤ d+h) (hB : B.natDegree ≤ d)
    (hD : D.natDegree ≤ d-h-1)
    (ha : ∀ j, (A.coeff j).natAbs ≤ 2^(16000*h))
    (hb : ∀ j, (B.coeff j).natAbs ≤ 2^(16000*h))
    (hd : ∀ j, (D.coeff j).natAbs ≤ 2^(16000*h))
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0)
    (hdiv : (X - C (n:ℤ))^(h/125+3) ∣ form A B D m) : False :=
  wronskian hs le_rfl hn hl hA hB hD ha hb hd hne hdiv

end Erdos699.Peaks.Eight.ShortSpan.Three
