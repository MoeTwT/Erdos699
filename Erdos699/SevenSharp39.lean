module

public import Erdos699.SevenSharpHead
public import Erdos699.SevenSharp39Data
import all Erdos699.SevenChebyshev

/-!
# A Chebyshev bound with constant 39/25 in units of log 2

Use the same period of length 210 as in the first bound. Evaluating
the logarithmic errors at the individual factorial arguments gives
enough room above 8192. The initial segment is checked directly.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Real

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Cheb39

def rate : ℚ := 39 / 25
def cost (C : List Tail) : ℚ := rate / 2 * charge C

private theorem small {n : ℕ} (hn : n ≤ 8192) :
    log (Nat.lcmUpto n : ℝ) ≤ (rate:ℝ)*n*log 2 := by
  have h0 : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
  by_cases he : n = 0
  · simp [he,h0]
  have h := checked Nat.lcmUpto lcm_next 8192 0 (by rw [h0]; exact tested) n (by omega) (by omega)
  have hl := log_le_log (by exact_mod_cast Nat.lcmUpto_pos n : 0 < (Nat.lcmUpto n:ℝ))
    (show (Nat.lcmUpto n:ℝ) ≤ 2^(39*n/25) by exact_mod_cast h)
  rw [log_pow] at hl
  have hr : ((39*n/25:ℕ):ℝ) ≤ (rate:ℝ)*n := by
    norm_num [rate]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (39*n) 25
  exact hl.trans (mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num)))

private theorem pos_ready : ∀ e ∈ pos210, Sharp.ready e 1 8192 := by
  have h : (pos210.all fun e => decide (Sharp.ready e 1 8192)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem neg_ready : ∀ e ∈ neg210, Sharp.ready e 1 8192 := by
  have h : (neg210.all fun e => decide (Sharp.ready e 1 8192)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem step {n : ℕ} (hn : 8192 ≤ n) :
    log (Nat.lcmUpto n : ℝ) ≤ log (Nat.lcmUpto (n/6) : ℝ) +
      ((rate:ℝ) * (5/6)) * (n * log 2) := by
  have hm := mass_mono (N:=n) (point_mass n)
  rw [mass_add, mass_add, mass_cut (le_refl n), mass_cut (Nat.div_le_self n 6)] at hm
  have hp := (Sharp.floor_bound (h:=15) pos_ready (by decide) (by decide) hn (by decide)).2
  have hb := (Sharp.floor_bound (h:=15) neg_ready (by decide) (by decide) hn (by decide)).1
  simp only [one_mul] at hp hb
  rw [show slopeSum pos210 = slopeSum neg210 by decide +kernel] at hp
  have hc : highSum pos210 - lowSum neg210 +
      (Sharp.errSum pos210 15 + Sharp.errSum neg210 15) / 8192 ≤ rate*(5/6) := by
    decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).2 hc
  push_cast at hc'
  have hs := mul_le_mul_of_nonneg_right hc'
    (mul_nonneg (Nat.cast_nonneg n) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  linarith only [hm,hp,hb,hs]

theorem lcm_sharp (n : ℕ) : log (Nat.lcmUpto n : ℝ) ≤ (rate:ℝ)*n*log 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 8192 with h | h
    · exact small h
    have hd : ((n/6:ℕ):ℝ) ≤ n/(6:ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self n 6
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num [rate] : (0:ℝ) ≤ rate))
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [step h.le, ih (n/6) (by omega), hh]

theorem cut_cost_sharp {N v : ℕ} (hv : v ≤ N) :
    mass N (fun q => if q ≤ v then 1 else 0) ≤ (rate:ℝ)*v*log 2 := by
  rw [mass_cut hv]
  exact lcm_sharp v

theorem tail_bound_sharp {C : List Tail} (hC : ∀ e ∈ C, 0 < e.c) (N : ℕ) :
    mass N (fun q => (costs C N q:ℝ)) ≤ cost C * (N * log 2) := by
  induction C with
  | nil => simp [costs,cost,charge,mass_zero]
  | cons e C ih =>
    have hc := hC e (by simp)
    have h := ih (fun u hu => hC u (by simp [hu]))
    have hf (q : ℕ) : (costs (e::C) N q:ℝ) =
        e.w*(if q ≤ N/e.c then 1 else 0 : ℝ) + costs C N q := by
      simp [costs, Nat.le_div_iff_mul_le hc, mul_comm q e.c]
    have hq : cost (e::C) = rate*(e.w:ℚ)/e.c + cost C := by
      unfold cost
      rw [show charge (e::C) = 2*(e.w:ℚ)/e.c + charge C by rfl]
      ring
    simp only [hf]
    rw [mass_add,mass_mul,hq]
    push_cast
    rw [add_mul]
    apply add_le_add _ h
    apply le_trans (mul_le_mul_of_nonneg_left (cut_cost_sharp (Nat.div_le_self N e.c))
      (by positivity : (0:ℝ) ≤ e.w))
    have hu : ((N/e.c:ℕ):ℝ) ≤ N/(e.c:ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N e.c)
    calc
      _ ≤ (e.w:ℝ) * ((rate:ℝ) * (N/(e.c:ℝ)) * log 2) := by
        have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
        have hr : (0:ℝ) ≤ rate := by norm_num [rate]
        gcongr
      _ = _ := by ring


end Cheb39

theorem Sharp.sharp39 : Sharp.Cut (39 / 50) := by
  intro C hC N
  rw [show (39/50:ℚ) = Cheb39.rate / 2 by norm_num [Cheb39.rate]]
  exact Cheb39.tail_bound_sharp hC N

end Erdos699.Seven.Analytic
