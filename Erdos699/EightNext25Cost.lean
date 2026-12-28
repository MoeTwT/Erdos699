module

public import Erdos699.EightNext25Logs
public import Erdos699.EightHkSigned
import all Erdos699.EightHkSigned
import all Erdos699.EightHkLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Denominator costs for a single close pair

Use the same quadratic maximum for the pair of distance 128 at two
and the pair of distance 125 at five. The isolated contribution at
three uses a linear bound after translating the moments.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Next25
open Real Slots Nine FourPoint.Local
set_option maxHeartbeats 3200000
set_option Elab.async false

theorem cost_prime {n p e R k H I L U : ℕ} {q : ℚ}
    (hn : 0 < n) (hp : p.Prime) (hk : 0 < k) (hR : 0 < R) (hlog : (H:ℝ)*R ≤ log n)
    (hl : 0 < L) (hlo : (L:ℝ) ≤ 1000000000 * (e * log p))
    (hhi : 1000000000 * (e * log p) ≤ (U:ℝ))
    (hv : ∃ u : ℕ, u ≤ k*R ∧
        (u:ℤ)*depth n 9 p + (e:ℤ)*u*((u:ℤ)-(I*R:ℕ)) ≤ padicValRat p q) :
    1000000000 * ((q.den.factorization p:ℝ) * log p) ≤
      (k:ℝ)*R*R * (Six2061.peak (I*U - (H*1000)*low 9 1000000 n p) (k*L):ℝ) := by
  let g : Parameters := ⟨I,k,0,0,k,H,hk,le_rfl⟩
  have hb := Parameters.depth_budget (g:=g) hn hp.pos hlog
  have h := Parameters.signed_one (g:=g) (I:=I) (e:=e) hR hp hb hv
  let a := low 9 1000000 n p
  let F := fun s : ℝ => s*((I:ℝ)*(e*log p) - (H:ℝ)*((a:ℝ)/1000000)) -
    (k:ℝ)*(e*log p)*s^2
  obtain ⟨s,hs,hden⟩ := denominator_of_signed hp q
    (F:=fun s => g.factor R * F s) (by simp [F]) h
  have hb₁ := mul_le_mul_of_nonneg_right hhi (mul_nonneg (Nat.cast_nonneg (α:=ℝ) I) hs.1)
  have hb₂ := mul_le_mul_of_nonneg_right hlo (show 0 ≤ (k:ℝ)*s^2 by positivity)
  have hb₃ := Parameters.shifted hs (I*U) 0 ((H*1000)*a) (k*L) (Nat.mul_pos hk hl)
  rw [Nat.sub_zero] at hb₃
  push_cast at hb₃
  refine (mul_le_mul_of_nonneg_left hden (by norm_num : (0:ℝ) ≤ 1000000000)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Parameters.factor_pos (g:=g) hR).le
  change 1000000000 * F s ≤ (Six2061.peak (I*U - (H*1000)*a) (k*L):ℝ)
  unfold F
  linarith only [hb₁,hb₂,hb₃]

theorem cost_three {k R M G : ℕ} {q : ℚ} (hk : k ≤ M)
    (hg : (M-k)*1098612289 ≤ G*10000000)
    (hv : q.den.factorization 3 ≤ (k*R) * (M*R - k*R)) :
    1000000000 * ((q.den.factorization 3:ℝ)*log 3) ≤
      (k:ℝ)*R*R * ((G:ℝ)*10000000) := by
  rw [← Nat.sub_mul] at hv
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.2 hv)
    (show 0 ≤ log 3 by exact log_nonneg (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left log_three_upper
    (Nat.cast_nonneg (α:=ℝ) (k*R*((M-k)*R)))
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.2 hg)
    (show 0 ≤ (k:ℝ)*R*R by positivity)
  push_cast at h₁ h₂ h₃
  rw [Nat.cast_sub hk] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end Erdos699.Peaks.Eight.Hk.Next25
