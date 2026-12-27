module

public import Erdos699.EightSix2061Price
public import Erdos699.EightFourLocalDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three local costs in the normalization used for order 2061

The scale is S = 10000 R, the number of rows is k = 432 R.
The valuation of the numerator is discarded when bounding the denominator.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.FourPoint.Local
open Real Six2061
set_option maxHeartbeats 2000000

def volume (R : ℕ) : ℝ := 432*(R:ℝ)*(10000*R)

def budget (R a : ℕ) : ℝ := 12185*(R:ℝ)*((a:ℝ)/1000000)

private theorem ratio {R u v : ℕ} (hR : 0 < R) (hk : u+v=432*R) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, (u:ℝ)=432*(R:ℝ)*s ∧ (v:ℝ)=432*(R:ℝ)*(1-s) := by
  have hi : (u:ℝ) + v = 432*(R:ℝ) := by exact_mod_cast hk
  have h : 0 < 432*(R:ℝ) := by positivity
  let s := (u:ℝ)/(432*R)
  have he : (u:ℝ) = 432*(R:ℝ)*s := (mul_div_cancel₀ _ h.ne').symm
  have hs : s ≤ 1 := (div_le_one h).2 (le_trans (le_add_of_nonneg_right (by positivity)) hi.le)
  refine ⟨s,⟨div_nonneg (by positivity) h.le,hs⟩,he,?_⟩
  linarith only [he,hi]

theorem denominator_of_signed {p : ℕ} (hp : p.Prime) (q : ℚ) {F : ℝ → ℝ} (h₀ : 0 ≤ F 0)
    (h : ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat p q : ℝ)*log p ≤ F s) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, (q.den.factorization p : ℝ)*log p ≤ F s := by
  rcases q.num_or_den_zero_padicVal hp with hu | hv
  · obtain ⟨s,hs,hv⟩ := h
    refine ⟨s,hs,?_⟩
    simpa only [padicValRat_def,hu,Nat.multiplicity_eq_factorization hp,
      Nat.cast_zero,zero_sub,Int.cast_neg,Int.cast_natCast,neg_neg] using hv
  · rw [Nat.multiplicity_eq_factorization hp] at hv
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa only [hv,Nat.cast_zero,zero_mul] using h₀⟩

theorem signed_two {R A a : ℕ} {q : ℚ} (hR : 0 < R)
    (ha : budget R a ≤ (A:ℝ) * log 2)
    (h : ∃ u v : ℕ, u+v=432*R ∧
      (u:ℤ)*A + 3*u*((u:ℤ)-(5155*R:ℕ)) + (v:ℤ)*((v:ℤ)-(4845*R:ℕ)) ≤ padicValRat 2 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 2 q : ℝ)*log 2 ≤ volume R * lossTwo a s := by
  obtain ⟨u,v,hk,hv⟩ := h
  obtain ⟨s,hs,hu,hv'⟩ := ratio hR hk
  refine ⟨s,hs,?_⟩
  have hlog : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  have hc := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.2 hv)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hh := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) u)
  push_cast at hc
  rw [hu,hv'] at hc
  rw [hu,budget] at hh
  unfold volume lossTwo
  rw [hlog]
  linarith only [hc,hh]

private theorem signed_one {R A a I e p : ℕ} {q : ℚ} (hR : 0 < R) (hp : p.Prime)
    (ha : budget R a ≤ (A:ℝ) * log p)
    (h : ∃ u : ℕ, u ≤ 432*R ∧
      (u:ℤ)*A + (e:ℤ)*u*((u:ℤ)-(I*R:ℕ)) ≤ padicValRat p q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat p q : ℝ)*log p ≤ volume R *
      (s*((I:ℝ)/10000 * (e*log p) - 12185/10000*((a:ℝ)/1000000)) -
        432/10000 * (e*log p) * s^2) := by
  obtain ⟨u,hk,hv⟩ := h
  obtain ⟨s,hs,hu,_⟩ := ratio hR (Nat.add_sub_of_le hk)
  refine ⟨s,hs,?_⟩
  have hl : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hc := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.2 hv) (log_nonneg hl)
  have hh := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) u)
  push_cast at hc
  rw [hu] at hc
  rw [hu,budget] at hh
  unfold volume
  linarith only [hc,hh]

theorem signed_three {R B b : ℕ} {q : ℚ} (hR : 0 < R)
    (hb : budget R b ≤ (B:ℝ)*log 3)
    (h : ∃ u : ℕ, u ≤ 432*R ∧
      (u:ℤ)*B + ((2:ℕ):ℤ)*u*((u:ℤ)-(4969*R:ℕ)) ≤ padicValRat 3 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 3 q : ℝ)*log 3 ≤ volume R * lossThree b s := by
  have hlog : log 9 = 2*log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow]
    norm_num
  simpa only [lossThree, hlog, Nat.cast_ofNat] using
    signed_one (p:=3) (I:=4969) (e:=2) hR (by decide) (by simpa using hb) h

theorem signed_seven {R D d : ℕ} {q : ℚ} (hR : 0 < R)
    (hd : budget R d ≤ (D:ℝ)*log 7)
    (h : ∃ u : ℕ, u ≤ 432*R ∧
      (u:ℤ)*D + ((1:ℕ):ℤ)*u*((u:ℤ)-(4908*R:ℕ)) ≤ padicValRat 7 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 7 q : ℝ)*log 7 ≤ volume R * lossSeven d s := by
  simpa only [lossSeven, Nat.cast_ofNat, Nat.cast_one, one_mul] using
    signed_one (p:=7) (I:=4908) (e:=1) hR (by decide) (by simpa using hd) h

end Erdos699.Peaks.Eight.FourPoint.Local
