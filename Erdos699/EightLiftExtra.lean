module

public import Erdos699.EightLiftLine
public import Erdos699.EightLiftDirections

/-! # Multiplicity gained along one of three directions

A block of length r contributes r times the least of the three
local weights if it goes to one of the axes or their difference.
The integer Z accounts for the rest of the required multiplicity.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Finset Slots
set_option Elab.async false
set_option maxHeartbeats 2400000

def least (a b c : ℕ) := min (min a b) c

private theorem grow {q u x a k : ℕ} (h : q*u ∣ x) (hk : k ≤ a) :
    q^a * u^k ∣ x^a := by
  apply dvd_trans _ (pow_dvd_pow_of_dvd h a)
  rw [mul_pow]
  exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ hk)

theorem gain {q u x y z : ℕ} (a b c : ℕ) (hx : q ∣ x) (hy : q ∣ y) (hz : q ∣ z)
    (h : q*u ∣ x ∨ q*u ∣ y ∨ q*u ∣ z) :
    q^(a+b+c) * u^(least a b c) ∣ x^a * y^b * z^c := by
  have ha : least a b c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb : least a b c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hc : least a b c ≤ c := min_le_right _ _
  rw [pow_add, pow_add]
  rcases h with h|h|h
  · rw [Nat.mul_right_comm _ (q^c), Nat.mul_right_comm (q^a)]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (grow h ha) (pow_dvd_pow_of_dvd hy _))
      (pow_dvd_pow_of_dvd hz _)
  · rw [Nat.mul_right_comm _ (q^c), Nat.mul_assoc (q^a)]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (grow h hb))
      (pow_dvd_pow_of_dvd hz _)
  rw [Nat.mul_assoc _ (q^c)]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _))
    (grow h hc)

def extra (n j p t s e r : ℕ) : Prop :=
  p^(e+r) ∣ j-s ∨ p^(e+r) ∣ n-j-(t-s) ∨ p^(e+r) ∣ line n j (tag t s)

def covered (n j Z p t s e k : ℕ) : Prop :=
  ∃ r ≤ e, extra n j p t s e r ∧ (p^(e-r))^k ∣ Z

theorem cover_plain {n j Z p t s e k : ℕ} (hs : j % p^e = s) (h : (p^e)^k ∣ Z) :
    covered n j Z p t s e k :=
  ⟨0, Nat.zero_le _, Or.inl (by rw [Nat.add_zero, ← hs]; exact Nat.dvd_sub_mod _),h⟩

theorem cover_gain {n j Z p t s e : ℕ} (a b c : ℕ)
    (hx : p^e ∣ j-s) (hy : p^e ∣ n-j-(t-s)) (hz : p^e ∣ line n j (tag t s))
    (h : covered n j Z p t s e (least a b c)) :
    (p^e)^(a+b+c+least a b c) ∣
      (j-s)^a * (n-j-(t-s))^b * line n j (tag t s)^c * Z := by
  obtain ⟨r,hr,hg,hd⟩ := h
  unfold extra at hg
  rw [pow_add] at hg
  have hu := Nat.mul_dvd_mul (gain a b c hx hy hz hg) hd
  rw [Nat.mul_assoc _ ((p^r)^_), ← mul_pow, ← pow_add, Nat.add_sub_of_le hr] at hu
  rwa [pow_add (p^e) (a+b+c)]

variable {n j p t e r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem extra_of_digit (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e)
    (hd : n % p^(e+r) = p^e+t ∨ n % p^(e+r) = 2*p^e+t) :
    extra n j p t (j%p^e) e r := by
  have hg := (central_gap hij hj hbad).le
  rcases hd with hd|hd
  · rw [← one_mul (p^e)] at hd
    obtain ⟨s,u,rfl,_,hu,hx,hy⟩ := block_split hij hj hbad hp hp8 ht he hd
    rcases Nat.eq_zero_or_pos u with h|h
    · rw [h,zero_mul] at hx
      exact Or.inl (Nat.modEq_zero_iff_dvd.mp hx)
    rw [show 1-u = 0 by omega,zero_mul] at hy
    exact Or.inr (Or.inl (Nat.modEq_zero_iff_dvd.mp hy))
  obtain ⟨s,rfl,_,h⟩ := two_directions_gap hij hj hbad hp hp8 ht he hd hg
  unfold extra
  rwa [line_eq hg ht]

end Erdos699.Peaks.Eight.LiftDigit
