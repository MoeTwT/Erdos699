module

public import Erdos699.EightJointColumns

/-!
# Reducing an arbitrary affine congruence to a short positive slope

At a prime with row digit t the two column digits sum to t. Reflecting
the column therefore replaces the slope a by 1-a. This needs no inverse
modulo m and works for composite moduli as well.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1000000

variable {n j m a b c r s t M : ℕ}

theorem slope_cases (hm : 2 ≤ m) (a : ℕ) :
    (∃ c, 1 ≤ c ∧ 2*c ≤ m+1 ∧ c ≡ a [MOD m]) ∨
    (∃ c, 1 ≤ c ∧ 2*c ≤ m+1 ∧ c+a ≡ 1 [MOD m]) := by
  have ha := Nat.mod_lt a (by omega : 0 < m)
  by_cases hz : a%m = 0
  · right
    refine ⟨1, le_rfl, by omega, ((Nat.mod_modEq a m).symm.add_left 1).trans ?_⟩
    rw [hz, Nat.add_zero]
  by_cases hc : 2*(a%m) ≤ m+1
  · exact Or.inl ⟨a%m, by omega, hc, Nat.mod_modEq a m⟩
  right
  refine ⟨m+1-a%m, by omega, by omega,
    ((Nat.mod_modEq a m).symm.add_left _).trans ?_⟩
  rw [Nat.sub_add_cancel (by omega : a%m ≤ m+1)]
  exact Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)

theorem slope_direct (hm : 2 ≤ m) (hc : 1 ≤ c) (ha : c ≡ a [MOD m])
    (ht : r ≤ t) (hr : r ≡ a*t+b [MOD m]) :
    c*t-r ≡ m-b%m [MOD m] := by
  have hle := ht.trans (Nat.le_mul_of_pos_left t hc)
  have hb : b+(m-b%m) ≡ 0 [MOD m] := by
    refine ((Nat.mod_modEq b m).symm.add_right _).trans ?_
    rw [Nat.add_sub_of_le (Nat.mod_lt b (by omega : 0 < m)).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h := ((hr.trans ((ha.symm.mul_right t).add_right b)).add_right (m-b%m))
  rw [Nat.add_assoc] at h
  apply Nat.ModEq.add_left_cancel' r
  rw [Nat.add_sub_of_le hle]
  exact (h.trans (hb.add_left (c*t))).symm

theorem slope_reflected (hc : 1 ≤ c) (ha : c+a ≡ 1 [MOD m])
    (ht : r+s = t) (hr : r ≡ a*t+b [MOD m]) :
    c*t-s ≡ b [MOD m] := by
  have hle := Nat.le_mul_of_pos_left t hc
  apply Nat.ModEq.add_left_cancel' t
  rw [show t+(c*t-s) = c*t+r by omega]
  refine (hr.add_left (c*t)).trans ?_
  rw [← Nat.add_assoc, ← Nat.add_mul]
  simpa only [one_mul] using (ha.mul_right t).add_right b

/-- Common premise for the affine and the vertical projections. -/
def Escapes (n m M : ℕ) : Prop :=
  ∀ x c d : ℕ, Allowed n x → x+8 ≤ n → 1 ≤ c → 2*c ≤ m+1 →
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (c*(n%p)-x%p ≡ d [MOD m])

theorem affine_of_escapes (h : Fails n j) (hm : 2 ≤ m)
    (he : Escapes n m M) (a b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (j%p ≡ a*(n%p)+b [MOD m]) := by
  have hj := h.1
  have hn := h.2.1
  rcases slope_cases hm a with ⟨c,hc,hc',ha⟩|⟨c,hc,hc',ha⟩
  · obtain ⟨p,hp,hd,hv⟩ := he j c (m-b%m) (both h).1 (by omega) hc hc'
    exact ⟨p,hp,hd,fun hr => hv (slope_direct hm hc ha (((both h).1.2 p hp).1) hr)⟩
  · obtain ⟨p,hp,hd,hv⟩ := he (n-j) c b (both h).2 (by omega) hc hc'
    exact ⟨p,hp,hd,fun hr => hv (slope_reflected hc ha (point hj hn h.2.2 hp).2.1 hr)⟩

theorem vertical_of_escapes (h : Fails n j) (hm : 2 ≤ m)
    (he : Escapes n m M) (b : ℕ) :
    ∃ p ∈ primes n, ¬ top n 8 p ∣ M ∧ ¬ (n%p ≡ b [MOD m]) := by
  have hj := h.1
  have hn := h.2.1
  have hx : Allowed n 0 := ⟨Nat.zero_le _, by intro p hp; simp⟩
  obtain ⟨p,hp,hd,hv⟩ := he 0 1 b hx (by omega) le_rfl (by omega)
  exact ⟨p,hp,hd,by simpa only [one_mul, Nat.zero_mod, Nat.sub_zero] using hv⟩

end Erdos699.Peaks.Eight.JointForm
