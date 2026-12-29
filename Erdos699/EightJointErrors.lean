module

public import Erdos699.EightJointProjection

/-!
# The cost of missing the plane

There are 204 triples of labels. A nonzero error absorbs the full
prime power at that triple. At zeros we insert the factor one.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000000000

def error (a b c d : ℤ) (t r s : ℕ) := a*(r:ℤ)+b*s-c*t-d

def cost (a b c d : ℤ) : ℕ :=
  ∏ t ∈ range 8, ∏ r ∈ range (t+1), ∏ s ∈ range (t+1),
    max 1 (error a b c d t r s).natAbs

variable {a b c d : ℤ} {n t r s q : ℕ}

theorem cost_pos : 0 < cost a b c d :=
  prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => lt_of_lt_of_le
    Nat.zero_lt_one (le_max_left _ _)

theorem cost_dvd (ht : t < 8) (hr : r ≤ t) (hs : s ≤ t) (he : error a b c d t r s ≠ 0)
    (hd : (q:ℤ) ∣ error a b c d t r s) : q ∣ cost a b c d := by
  have hd' : q ∣ (error a b c d t r s).natAbs := Int.natAbs_dvd_natAbs.mpr hd
  have h : q ∣ max 1 (error a b c d t r s).natAbs := by
    rw [max_eq_right (Int.natAbs_pos.mpr he)]
    exact hd'
  unfold cost
  apply dvd_trans _ (dvd_prod_of_mem _ (mem_range.mpr ht))
  apply dvd_trans _ (dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hr)))
  exact h.trans (dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hs)))

theorem cost_bound (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hc : 0 ≤ c) (hc' : 2*c ≤ a+b) :
    cost a b c d ≤ (32*max b.natAbs d.natAbs)^204 := by
  let V := max b.natAbs d.natAbs
  have entry (t r s : ℕ) (ht : t < 8) (hr : r < t+1) (hs : s < t+1) :
      max 1 (error a b c d t r s).natAbs ≤ 32*V := by
    have aux (z : ℤ) (u : ℕ) (hz : 0 ≤ z) (hz' : z ≤ b) (hu : u ≤ 7) :
        0 ≤ z*u ∧ z*u ≤ 7*b := by
      refine ⟨mul_nonneg hz (by omega), ?_⟩
      nlinarith [mul_nonneg hz (show 0 ≤ 7-(u:ℤ) by omega)]
    have := aux a r ha hab (by omega)
    have := aux b s hb.le le_rfl (by omega)
    have := aux c t hc (by omega) (by omega)
    unfold error V
    omega
  let B := 32*V
  have hrow (t : ℕ) (ht : t ∈ range 8) :
      (∏ r ∈ range (t+1), ∏ s ∈ range (t+1), max 1 (error a b c d t r s).natAbs)
        ≤ B^((t+1)*(t+1)) := by
    rw [pow_mul]
    apply le_trans (prod_le_pow_card _ _ (B^(t+1)) ?_)
    · rw [card_range]
    intro r hr
    exact (prod_le_pow_card _ _ B (fun s hs => entry t r s (mem_range.mp ht)
      (mem_range.mp hr) (mem_range.mp hs))).trans_eq (by rw [card_range])
  unfold cost
  refine (prod_le_prod hrow).trans_eq ?_
  rw [prod_pow_eq_pow_sum, show (∑ t ∈ range 8, (t+1)*(t+1)) = 204 by decide]

private theorem scale {x : ℕ} (hx : 0 < x) (hn : x^100000000 ≤ n) :
    (x^5)^(204*1000000) ≤ n^11 := by
  apply le_trans _ (Nat.pow_le_pow_left hn 11)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hx (by decide)

theorem cost_small (hn : 2^100000000 ≤ n) (hn' : 1 < n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hc : 0 ≤ c) (hc' : 2*c ≤ a+b)
    (hv : (max b.natAbs d.natAbs)^3000 ≤ n) :
    (cost a b c d)^1000000 ≤ n^71910 := by
  have h₁ := scale (by decide : 0 < 2) hn
  have h₂ : (max b.natAbs d.natAbs)^(204*1000000) ≤ n^68000 := by
    rw [show 204*1000000 = 3000*68000 by decide, pow_mul]
    exact Nat.pow_le_pow_left hv _
  refine (Nat.pow_le_pow_left (cost_bound ha hab hb hc hc') _).trans ?_
  rw [← pow_mul, mul_pow, show (32:ℕ) = 2^5 by decide]
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (Nat.zero_lt_one.trans hn') (by decide)

end Erdos699.Peaks.Eight.JointForm
