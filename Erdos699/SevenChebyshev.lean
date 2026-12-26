module

public import Erdos699.SevenEntropy
public import Erdos699.SevenChebyshevData

/-!
# A uniform bound for the logarithm of a least common multiple

A floor combination with period 210 majorizes the prime powers in
the interval (N/6,N]. The ten factorial estimates and the recurrence
give the factor 8/5 in units of log 2. The initial range uses integer
least common multiples and fifth powers.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Real ChebData

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 300000000

def cutRate : ℚ := 8 / 5
def sharpCharge (C : List Tail) : ℚ := cutRate / 2 * charge C

private theorem lcm_next (n : ℕ) :
    Nat.lcmUpto (n+1) = Nat.lcm (n+1) (Nat.lcmUpto n) := by
  have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  exact (congrArg (fun s : Finset ℕ => s.lcm id) h).trans
    (Finset.lcm_insert (b:=n+1) (f:=id) (s:=Finset.Icc 1 n))

private theorem initial_lcm {n : ℕ} (hn : n ≤ 4096) :
    log (Nat.lcmUpto n : ℝ) ≤ (cutRate:ℝ)*n*log 2 := by
  have h0 : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
  by_cases he : n = 0
  · simp [he,h0]
  obtain ⟨z,hz⟩ := scan_checked
  have h := scan_sound Nat.lcmUpto lcm_next 4096 0 z (by rw [h0]; exact hz) n (by omega) (by omega)
  have h₁ := log_le_log
    (pow_pos (by exact_mod_cast Nat.lcmUpto_pos n : 0 < (Nat.lcmUpto n:ℝ)) 5)
    (show (Nat.lcmUpto n:ℝ)^5 ≤ 2^(8*n) by exact_mod_cast h)
  rw [log_pow, log_pow] at h₁
  push_cast at h₁
  norm_num [cutRate]
  linarith only [h₁]

private def pos210 : List Rated :=
  [⟨1,1,1,0⟩,⟨1,10,1,217705⟩,⟨1,14,1,249518⟩,⟨1,30,1,321577⟩]

private def neg210 : List Rated :=
  [⟨1,2,1,65536⟩,⟨1,3,1,103872⟩,⟨1,5,1,152169⟩,
   ⟨1,7,1,183982⟩,⟨1,42,1,353390⟩,⟨1,210,1,505560⟩]

private theorem point_mass (N q : ℕ) (hq : 1 < q) :
    (if q ≤ N then 1 else 0 : ℝ) + floors (raw neg210) N q ≤
    (if q ≤ N/6 then 1 else 0 : ℝ) + floors (raw pos210) N q := by
  have h : (if q ≤ N then 1 else 0 : ℕ) + floors (raw neg210) N q ≤
      (if q ≤ N/6 then 1 else 0 : ℕ) + floors (raw pos210) N q := by
    simp only [floors,raw,pos210,neg210,Rated.term,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil, Nat.add_zero, one_mul]
    exact scaled210 N q hq
  exact_mod_cast h

private theorem pos_ok : ∀ e ∈ pos210, e.ok := by
  have h : (pos210.all fun e => decide e.ok) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem neg_ok : ∀ e ∈ neg210, e.ok := by
  have h : (neg210.all fun e => decide e.ok) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem lcm_step {n : ℕ} (hn : 4096 ≤ n) :
    log (Nat.lcmUpto n : ℝ) ≤ log (Nat.lcmUpto (n/6) : ℝ) +
      ((cutRate:ℝ) * (5/6)) * (n * log 2) := by
  have hm := mass_mono (N:=n) (point_mass n)
  rw [mass_add, mass_add, mass_cut (le_refl n), mass_cut (Nat.div_le_self n 6)] at hm
  have hp := (floor_bound pos_ok (show 1 ≤ n by omega)).2
  have hb := (floor_bound neg_ok (show 1 ≤ n by omega)).1
  rw [show slopeSum pos210 = slopeSum neg210 by decide +kernel,
    show weight pos210 = 4 by decide] at hp
  rw [show weight neg210 = 6 by decide] at hb
  push_cast at hp hb
  have hlog := log_budget 1 4096 n 14 (by decide) (by decide) hn (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at hlog
  have hc : highSum pos210 - lowSum neg210 + (10:ℚ)*14/4096 ≤ cutRate*(5/6) := by
    decide +kernel
  have hc' : (highSum pos210:ℝ) - lowSum neg210 + 10*14/4096 ≤ (cutRate:ℝ)*(5/6) := by
    have h := (Rat.cast_le (K:=ℝ)).2 hc
    push_cast at h
    exact h
  have hs := mul_le_mul_of_nonneg_right hc'
    (mul_nonneg (Nat.cast_nonneg n) (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  linarith only [hm,hp,hb,hlog,hs]

theorem lcm_sharp (n : ℕ) : log (Nat.lcmUpto n : ℝ) ≤ (cutRate:ℝ)*n*log 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 4096 with h | h
    · exact initial_lcm h
    have hd : ((n/6:ℕ):ℝ) ≤ n/(6:ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self n 6
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num [cutRate] : (0:ℝ) ≤ cutRate))
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [lcm_step h.le, ih (n/6) (by omega), hh]

theorem cut_cost_sharp {N v : ℕ} (hv : v ≤ N) :
    mass N (fun q => if q ≤ v then 1 else 0) ≤ (cutRate:ℝ)*v*log 2 := by
  rw [mass_cut hv]
  exact lcm_sharp v

theorem tail_bound_sharp {C : List Tail} (hC : ∀ e ∈ C, 0 < e.c) (N : ℕ) :
    mass N (fun q => (costs C N q:ℝ)) ≤ sharpCharge C * (N * log 2) := by
  induction C with
  | nil => simp [costs,sharpCharge,charge,mass_zero]
  | cons e C ih =>
    have hc := hC e (by simp)
    have h := ih (fun u hu => hC u (by simp [hu]))
    have hf (q : ℕ) : (costs (e::C) N q:ℝ) =
        e.w*(if q ≤ N/e.c then 1 else 0 : ℝ) + costs C N q := by
      simp [costs, Nat.le_div_iff_mul_le hc, mul_comm q e.c]
    have hq : sharpCharge (e::C) = cutRate*(e.w:ℚ)/e.c + sharpCharge C := by
      unfold sharpCharge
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
      _ ≤ (e.w:ℝ) * ((cutRate:ℝ) * (N/(e.c:ℝ)) * log 2) := by
        have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
        have hr : (0:ℝ) ≤ cutRate := by norm_num [cutRate]
        gcongr
      _ = _ := by ring

end Erdos699.Seven.Analytic
