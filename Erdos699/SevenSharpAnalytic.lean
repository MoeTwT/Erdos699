module

public import Erdos699.SevenSharpEntropy
public import Erdos699.SevenFloorSweep

/-!
# A floor certificate using the actual factorial arguments

All inequalities on the certificate are independent of the index r.
A double carry is counted once per prime power, including powers at
which one of the degrees in the second form has just increased by one.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic.Sharp
open Real Pade

set_option maxHeartbeats 2800000

def budget (P B : List Rated) (C : List Tail) (S d L t h : ℕ) (rate : ℚ) : Prop :=
  0 < S ∧ 0 < d ∧ 0 < L ∧ 0 < t ∧ 4*S*t ≤ 2^h ∧
  (P.all fun e => decide (ready e S t)) = true ∧
  (B.all fun e => decide (ready e S t)) = true ∧
  (C.all fun e => decide (0 < e.c)) = true ∧
  slopeSum P = slopeSum B ∧
  errSum P h + errSum B h + (d:ℚ) * h + (d:ℚ) * high L * t ≤
    (lowSum P - highSum B - rate * charge C) * S * t

instance (P B : List Rated) (C : List Tail) (S d L t h : ℕ) (rate : ℚ) :
    Decidable (budget P B C S d L t h rate) := by unfold budget; infer_instance

def Cut (rate : ℚ) : Prop :=
  ∀ {C : List Tail}, (∀ e ∈ C, 0 < e.c) → ∀ N : ℕ,
    mass N (fun q => (costs C N q:ℝ)) ≤ ((rate * charge C:ℚ):ℝ) * (N * log 2)

theorem plain : Cut 1 := by
  intro C hc N
  rw [one_mul]
  exact tail_bound hc N

theorem log_gain {P B : List Rated} {C : List Tail} {S d L t h r : ℕ} {rate : ℚ}
    (hb : budget P B C S d L t h rate) (hr : t ≤ r) :
    ((errSum P h:ℝ) + errSum B h) * ((r:ℝ) * log 2 / t) +
       d * (1 + log ((S*r:ℕ):ℝ)) + d * (r:ℝ) * log L ≤
    ((lowSum P:ℝ) - highSum B - ((rate*charge C:ℚ):ℝ)) * ((S*r:ℕ) * log 2) := by
  obtain ⟨hs,hd,hl,ht,he,_,_,_,_,hnum⟩ := hb
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hR : 0 < r := ht.trans_le hr
  have hnum' : (errSum P h:ℝ) + errSum B h + (d:ℝ) * h + (d:ℝ) * (high L:ℝ) * t ≤
      ((lowSum P:ℝ) - highSum B - ((rate*charge C:ℚ):ℝ)) * S * t := by exact_mod_cast hnum
  have a := mul_le_mul_of_nonneg_left (log_budget S t r h hs ht hr he)
    (by positivity : (0:ℝ) ≤ d)
  have b := mul_le_mul_of_nonneg_left (upper_log hl) (by positivity : (0:ℝ) ≤ d*(r:ℝ)*t)
  have c := mul_le_mul_of_nonneg_right hnum' (by positivity : (0:ℝ) ≤ r*log 2)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ))
  rw [Nat.cast_mul, add_mul, add_mul _ (_ * (1+_)), mul_assoc _ (_ / _) _,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [a,b,c]

theorem weighted_gain {P B : List Rated} {C : List Tail} {S d L t h r : ℕ} {f : ℕ → ℕ}
    {rate : ℚ} (cut : Cut rate) (hb : budget P B C S d L t h rate) (hr : t ≤ r)
    (hc : ∀ q, 1 < q → floors (raw P) (S*r) q ≤ floors (raw B) (S*r) q + costs C (S*r) q + d*f q) :
    1 + log ((S*r:ℕ):ℝ) + r * log L ≤ log (pack (S*r) f) := by
  have hg := log_gain hb hr
  obtain ⟨hs,hd,_,ht,hx₂,hp,hb',htl,he,_⟩ := hb
  simp only [List.all_eq_true, decide_eq_true_eq] at hp hb' htl
  have hp' := (floor_bound hp hs ht hr hx₂).1
  have hm := (floor_bound hb' hs ht hr hx₂).2
  have ht' := cut htl (S*r)
  have h₀ : mass (S*r) (fun q => (floors (raw P) (S*r) q:ℝ)) ≤
      mass (S*r) (fun q => (floors (raw B) (S*r) q:ℝ) + (costs C (S*r) q:ℝ) + d*(f q:ℝ)) :=
    mass_mono (fun q hq => by exact_mod_cast hc q hq)
  rw [mass_add, mass_add, mass_mul, ← log_pack (S*r) f] at h₀
  rw [he] at hp'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  linarith only [hg,hp',hm,ht',h₀]

theorem common_of_sweep {P B : List Rated} {C : List Tail} {x y z d L t h r s : ℕ}
    {rate : ℚ} (cut : Cut rate) (hb : budget P B C (x+y+z) d L t h rate) (hr : t ≤ r) (hs : s ≤ 1)
    (hc : ∀ q, 1 < q → floors (raw P) ((x+y+z)*r) q ≤
      floors (raw B) ((x+y+z)*r) q + costs C ((x+y+z)*r) q +
      d * doubleCarry (x*r) (y*r) (z*r) q) (A B' D : ℤ) :
    Slot.common (x*r) (y*r+s) (z*r) (L^r) A B' D := by
  have hg := weighted_gain cut hb hr hc
  have hL := hb.2.2.1
  have hN : 0 < (x+y+z)*r := Nat.mul_pos hb.1 (hb.2.2.2.1.trans_le hr)
  have hx : y*r+1 ≤ 2*((x+y+z)*r) := by
    have := Nat.mul_le_mul_right r (by omega : y ≤ x+y+z)
    omega
  have hy : log ((y*r+1:ℕ):ℝ) ≤ 1 + log (((x+y+z)*r:ℕ):ℝ) := by
    have ha := log_le_log (by positivity : 0 < ((y*r+1:ℕ):ℝ))
      (show ((y*r+1:ℕ):ℝ) ≤ 2 * (((x+y+z)*r:ℕ):ℝ) by exact_mod_cast hx)
    rw [log_mul (by norm_num) (by positivity)] at ha
    linarith only [ha,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw : (y*r+1) * L^r ≤ pack ((x+y+z)*r) (doubleCarry (x*r) (y*r) (z*r)) := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (log_le_log_iff (by positivity) (by exact_mod_cast pack_pos _ _)).mp
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
    exact (add_le_add_left hy _).trans hg
  rw [add_mul (x+y) z r, add_mul x y r] at hw
  exact ⟨_,_,by exact Nat.succ_pos _, hw, form_dvd hs (.inl ⟨rfl,rfl⟩) B' (-D),
    form_dvd hs (.inr ⟨rfl,rfl⟩) A D⟩

end Erdos699.Seven.Analytic.Sharp
