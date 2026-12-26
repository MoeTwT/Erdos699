module

public import Erdos699.EightAPForms
public import Erdos699.SevenFourRoot
import all Erdos699.SevenFourRoot

/-!
# Splitting odd seeds at the two endpoints

Write y² = 1 + 4t with y congruent to 1 modulo 4. The branch at
t = 0 gives a root congruent to 1 modulo t. The sum of the roots
is divisible by 2 exactly once, and the difference is prime to b.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP
open Finset Polynomial Erdos699.Seven.Four

structure OddSeed where
  t : ℤ
  y : ℤ
  a : ℕ
  b : ℕ
  e : ℕ
  f : ℕ
  g : ℕ

def OddSeed.good (s : OddSeed) : Prop :=
  s.y^2 = 1+4*s.t ∧ s.y % 4 = 1 ∧ 4 ∣ s.t ∧
  Nat.Prime s.b ∧ ¬(s.b:ℤ) ∣ (1-s.y) ∧
  1 ≤ s.e ∧ 1 ≤ s.f ∧ 2 ≤ s.g ∧
  (s.a:ℤ)^s.e ∣ s.y ∧ (s.b:ℤ)^s.f ∣ s.t ∧ (2:ℤ)^s.g ∣ s.t

instance (s : OddSeed) : Decidable s.good := by unfold OddSeed.good; infer_instance

theorem eval_at {p : ℚ[X]} {u : ℕ} (hd : X^u ∣ p)
    (hi : ∀ i, ∃ z : ℤ, (z : ℚ) = p.coeff i) (t : ℤ) :
    ∃ z : ℤ, (z : ℚ) * (t : ℚ)^u = p.eval (t:ℚ) := by
  obtain ⟨q,rfl⟩ := hd
  have hq (i : ℕ) : ∃ z : ℤ, (z : ℚ) = q.coeff i := by
    simpa only [coeff_X_pow_mul] using hi (i+u)
  let f (i : ℕ) : ℤ := (hq i).choose
  refine ⟨∑ i ∈ range (q.natDegree+1), f i * t^i, ?_⟩
  rw [eval_mul,eval_pow,eval_X,eval_eq_sum_range,mul_comm ((t : ℚ)^u)]
  congr 1
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [show (f i : ℚ) = q.coeff i from (hq i).choose_spec]

private theorem H_one (A u : ℕ) (t : ℤ) :
    ∃ z : ℤ, (H (u+1) (half A)).eval (t:ℚ) = 1 + t*(z : ℚ) := by
  have hd : (X : ℚ[X])^1 ∣ H (u+1) (half A) - 1 := by
    rw [X_pow_dvd_iff]
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [coeff_sub,coeff_H (by omega : 0 < u+1)]
    simp
  have h1 (i : ℕ) : ∃ z : ℤ, (z : ℚ) = (1 : ℚ[X]).coeff i := by
    rw [coeff_one]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨z,hz⟩ := eval_at hd (coeff_int_sub (H_int _ _) h1) t
  rw [pow_one,eval_sub,eval_one] at hz
  exact ⟨z, by rw [mul_comm (t:ℚ), hz]; ring⟩

private theorem H_square {s : OddSeed} (hs : s.good) (A u : ℕ) :
    ∃ z : ℤ, (z : ℚ) * (s.t:ℚ)^(u+1) =
      (H (u+1) (half A)).eval (s.t:ℚ) ^ 2 - ((s.y:ℚ)^2)^(2*A+1) := by
  let d := 2*A+1
  let v := u+d+1
  let p := H (u+1) (half A)
  have hd : (X : ℚ[X])^(u+1) ∣ p*p - H v (d : ℚ) := by
    rw [X_pow_dvd_iff]
    intro i hi
    have hiv : i < v := by unfold v; omega
    have he : half A + half A = (d : ℚ) := by unfold d half; push_cast; ring
    unfold p
    rw [coeff_sub,coeff_H_mul hi,coeff_H hiv,he,sub_self]
  obtain ⟨z,hz⟩ := eval_at hd
    (coeff_int_sub (coeff_int_mul (H_int _ _) (H_int _ _)) (nat_int _ _)) s.t
  have hl : line.eval (s.t:ℚ) = (s.y:ℚ)^2 := by
    rw [line,eval_add,eval_one,eval_mul,eval_C,eval_X]
    exact_mod_cast hs.1.symm
  rw [eval_sub,eval_mul,← pow_two,H_nat (by unfold v; omega : d < v),eval_pow,hl] at hz
  exact ⟨z,hz⟩

private theorem odd_power {s : OddSeed} (hs : s.good) (A : ℕ) :
    ∃ z : ℤ, s.y^(2*A+1) = s.y+s.t*z := by
  induction A with
  | zero => exact ⟨0, by ring⟩
  | succ A ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z*(1+4*s.t)+4*s.y,by rw [show 2*(A+1)+1 = 2*A+1+2 by omega,pow_add,hz,hs.1]; ring⟩

theorem OddSeed.factor {s : OddSeed} (h : s.good) (u : ℕ) :
    2*(2:ℤ)^(s.g*u+1) ∣ s.t^(u+1) ∧ (s.b:ℤ)^(s.f*u+1) ∣ s.t^(u+1) := by
  obtain ⟨_,_,_,_,_,_,hf,hg,_,hb,h2⟩ := h
  constructor
  · rw [← pow_succ']
    refine (pow_dvd_pow _ ?_).trans (show (2:ℤ)^(s.g*(u+1)) ∣ s.t^(u+1) by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd h2 _)
    rw [Nat.mul_succ]
    omega
  · refine (pow_dvd_pow _ ?_).trans (show (s.b:ℤ)^(s.f*(u+1)) ∣ s.t^(u+1) by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hb _)
    rw [Nat.mul_succ]
    omega

private theorem lift {s : OddSeed} (hs : s.good) {u : ℕ} {h r : ℤ}
    (hd : s.t^(u+1) ∣ h^2-r^2)
    (ha : ∃ y : ℤ, h = 1+s.t*y) (hb : ∃ y : ℤ, r = s.y+s.t*y) :
    (2 : ℤ)^(s.g*u+1) ∣ h-r ∧ (s.b : ℤ)^(s.f*u+1) ∣ h+r := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  obtain ⟨h2,hb⟩ := OddSeed.factor hs u
  obtain ⟨_,hy,ht,hp,hn,_,hf,_,_,hbt,_⟩ := hs
  rw [show h^2-r^2 = (h-r)*(h+r) by ring] at hd
  constructor
  · have h4v := dvd_mul_of_dvd_left ht v
    have h4w := dvd_mul_of_dvd_left ht w
    obtain ⟨a,he⟩ : (2 : ℤ) ∣ h+r := by omega
    have hm := h2.trans hd
    rw [he,mul_left_comm,mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hm
    have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    exact hp2.pow_dvd_of_dvd_mul_right _ (by omega) hm
  · have hp' : Prime (s.b : ℤ) := Nat.prime_iff_prime_int.mp hp
    have ht' : (s.b:ℤ) ∣ s.t := (dvd_pow_self _ (by omega : s.f ≠ 0)).trans hbt
    have hn' : ¬(s.b:ℤ) ∣ h-r := by
      intro hf'
      apply hn
      rw [show 1-s.y = (h-r)-s.t*(v-w) by rw [hv,hw]; ring]
      exact dvd_sub hf' (dvd_mul_of_dvd_left ht' _)
    exact hp'.pow_dvd_of_dvd_mul_left _ hn' (hb.trans hd)

theorem odd_root {s : OddSeed} (hs : s.good) (A u : ℕ) :
    ∃ h : ℤ, (h : ℚ) = (H (u+1) (half A)).eval (s.t:ℚ) ∧
      (2:ℤ)^(s.g*u+1) ∣ h - s.y^(2*A+1) ∧
      (s.b:ℤ)^(s.f*u+1) ∣ h + s.y^(2*A+1) := by
  obtain ⟨z,hz⟩ := H_one A u s.t
  let h : ℤ := 1+s.t*z
  have hh : (h : ℚ) = (H (u+1) (half A)).eval (s.t:ℚ) := by unfold h; rw [hz]; push_cast; rfl
  refine ⟨h,hh,lift hs ?_ ⟨z,rfl⟩ (odd_power hs A)⟩
  obtain ⟨t,ht⟩ := H_square hs A u
  refine ⟨t,?_⟩
  rw [← hh,← pow_mul,Nat.mul_comm 2 (2*A+1),pow_mul, mul_comm (t : ℚ)] at ht
  exact_mod_cast ht.symm

end Erdos699.Peaks.Eight.AP
