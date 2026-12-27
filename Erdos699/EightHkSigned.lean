module

public import Erdos699.EightHkLoss
public import Erdos699.EightFourLocalInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Signed valuations and the three local costs

The proportions of rows at a pair of close poles can be chosen separately
at each prime. Only the products of the scale and the pair sizes enter.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Parameters
open Real Slots Nine
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

variable {g : Parameters}

def factor (g : Parameters) (R : ℕ) : ℝ := g.k*(R:ℝ)*R

def budget (g : Parameters) (R a : ℕ) : ℝ := g.h*(R:ℝ)*((a:ℝ)/1000000)

theorem factor_pos {R : ℕ} (hR : 0 < R) : 0 < g.factor R := by
  have := g.hk
  unfold factor
  positivity

private theorem ratio {R u v : ℕ} (hR : 0 < R) (hk : u+v=g.k*R) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, (u:ℝ)=(g.k:ℝ)*(R:ℝ)*s ∧ (v:ℝ)=(g.k:ℝ)*(R:ℝ)*(1-s) := by
  have hi : (u:ℝ) + v = (g.k:ℝ)*(R:ℝ) := by exact_mod_cast hk
  have hk0 := g.hk
  have h : 0 < (g.k:ℝ)*(R:ℝ) := by positivity
  let s := (u:ℝ)/(g.k*R)
  have he : (u:ℝ) = (g.k:ℝ)*(R:ℝ)*s := (mul_div_cancel₀ _ h.ne').symm
  have hs : s ≤ 1 := (div_le_one h).2 (le_trans (le_add_of_nonneg_right (by positivity)) hi.le)
  refine ⟨s,⟨div_nonneg (by positivity) h.le,hs⟩,he,?_⟩
  linarith only [he,hi]

theorem signed_two {R A a : ℕ} {q : ℚ} (hR : 0 < R)
    (ha : g.budget R a ≤ (A:ℝ) * log 2)
    (h : ∃ u v : ℕ, u+v=g.k*R ∧
      (u:ℤ)*A + 3*u*((u:ℤ)-(g.even*R:ℕ)) + (v:ℤ)*((v:ℤ)-(g.odd*R:ℕ)) ≤ padicValRat 2 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 2 q : ℝ)*log 2 ≤ g.factor R * g.costTwo a s := by
  obtain ⟨u,v,hk,hv⟩ := h
  obtain ⟨s,hs,hu,hv'⟩ := ratio (g:=g) hR hk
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
  unfold factor costTwo
  rw [hlog]
  linarith only [hc,hh]

private theorem signed_one {R A a I e p : ℕ} {q : ℚ} (hR : 0 < R) (hp : p.Prime)
    (ha : g.budget R a ≤ (A:ℝ) * log p)
    (h : ∃ u : ℕ, u ≤ g.k*R ∧
      (u:ℤ)*A + (e:ℤ)*u*((u:ℤ)-(I*R:ℕ)) ≤ padicValRat p q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat p q : ℝ)*log p ≤ g.factor R *
      (s*((I:ℝ) * (e*log p) - (g.h:ℝ)*((a:ℝ)/1000000)) -
        (g.k:ℝ) * (e*log p) * s^2) := by
  obtain ⟨u,hk,hv⟩ := h
  obtain ⟨s,hs,hu,_⟩ := ratio (g:=g) hR (Nat.add_sub_of_le hk)
  refine ⟨s,hs,?_⟩
  have hl : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hc := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.2 hv) (log_nonneg hl)
  have hh := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) u)
  push_cast at hc
  rw [hu] at hc
  rw [hu,budget] at hh
  unfold factor
  linarith only [hc,hh]

theorem signed_three {R B b : ℕ} {q : ℚ} (hR : 0 < R)
    (hb : g.budget R b ≤ (B:ℝ)*log 3)
    (h : ∃ u : ℕ, u ≤ g.k*R ∧
      (u:ℤ)*B + ((2:ℕ):ℤ)*u*((u:ℤ)-(g.three*R:ℕ)) ≤ padicValRat 3 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 3 q : ℝ)*log 3 ≤ g.factor R * g.costThree b s := by
  have hlog : log 9 = 2*log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow]
    norm_num
  simpa only [costThree, hlog, Nat.cast_ofNat] using
    signed_one (g:=g) (p:=3) (I:=g.three) (e:=2) hR (by decide) (by simpa using hb) h

theorem signed_seven {R D d : ℕ} {q : ℚ} (hR : 0 < R)
    (hd : g.budget R d ≤ (D:ℝ)*log 7)
    (h : ∃ u : ℕ, u ≤ g.k*R ∧
      (u:ℤ)*D + ((1:ℕ):ℤ)*u*((u:ℤ)-(g.seven*R:ℕ)) ≤ padicValRat 7 q) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, -(padicValRat 7 q : ℝ)*log 7 ≤ g.factor R * g.costSeven d s := by
  simpa only [costSeven, Nat.cast_ofNat, Nat.cast_one, one_mul] using
    signed_one (g:=g) (p:=7) (I:=g.seven) (e:=1) hR (by decide) (by simpa using hd) h

theorem depth_budget {n R p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hr : g.h*(R:ℝ) ≤ log n) :
    g.budget R (low 9 1000000 n p) ≤ (depth n 9 p:ℝ) * log p := by
  have he : (n:ℝ)^(low 9 1000000 n p) ≤ ((p:ℝ)^(depth n 9 p))^1000000 := by
    exact_mod_cast low_pow 9 1000000 n hp
  have hs := log_le_log (by positivity) he
  rw [log_pow, log_pow, log_pow, Nat.cast_ofNat] at hs
  have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (low 9 1000000 n p))
  unfold budget
  linarith only [hs,hh]

end Erdos699.Peaks.Eight.Hk.Parameters
