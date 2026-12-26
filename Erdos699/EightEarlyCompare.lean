/-
The weighted factorial comparison is adapted from @sezryo's proof
in OmaThirtyFive.lean, Open Math Agents, Apache-2.0.
See LICENSES/OpenMathAgents-NOTICE.txt.
-/
module

public import Erdos699.SlotPeak

/-!
# A product lower bound for the eighth column

Every prime power at most eight divides one of the eight factors.
In particular the level 8 contributes in addition to 2 and 4.
-/

@[expose] public section
namespace Erdos699.Peaks.EightCRT
open E699Whole Finset Slots

theorem peak_le {n : ℕ} (hn : 8 ≤ n) (p : ℕ) : top n 8 p ≤ n := by
  obtain ⟨t, ht, h⟩ := locate (by decide : 1 ≤ 8) n p
  exact (Nat.le_of_dvd (by omega : 0 < n-t) h).trans (by omega)

theorem forced {n p e : ℕ} (hp : 0 < p) (h : p^e < top n 8 p) :
    p^(e+1) ∣ top n 8 p := by
  apply pow_dvd_pow
  by_contra! he
  exact h.not_ge (Nat.pow_le_pow_right hp (by omega))

private theorem power_le {n p d : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (ht : n % p^d < 8) : p^d ≤ top n 8 p := by
  have hdv : p^d ∣ n - n%p^d := Nat.dvd_sub_mod n
  have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp hdv
  apply Nat.pow_le_pow_right hp.pos
  exact he.trans (le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr ht))

private theorem carry_peak {n p d : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (hd : 1 ≤ d) (hc : p^d ≤ 8%p^d + (n-8)%p^d) : p^d ≤ top n 8 p := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  have hh := E699Whole.carry_residue hn hq hc
  have hl := Nat.mod_lt (n-8) (show 0 < p^d by omega)
  exact power_le hn hp (by have := Nat.mod_le 8 (p^d); omega)

private theorem log_peak {n p : ℕ} (hn : 8 ≤ n) (hp : p.Prime) :
    Nat.log p 8 ≤ Nat.log p (top n 8 p) := by
  have hq : p^Nat.log p 8 ≤ 8 := Nat.pow_log_le_self _ (by decide)
  exact Nat.le_log_of_pow_le hp.one_lt
    (power_le hn hp ((Nat.mod_lt _ (pow_pos hp.pos _)).trans_le hq))

private theorem choose_bound {n : ℕ} (hn : 8192 ≤ n) : n^8 ≤ 41000 * n.choose 8 := by
  have hd := Nat.pow_sub_le_descFactorial n 8
  rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 8 = 40320 by decide] at hd
  have hf := Nat.pow_le_pow_left (show 8185 * n ≤ 8192 * (n + 1 - 8) by omega) 8
  linarith only [hf, hd, Nat.zero_le (n.choose 8)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem lower {n j : ℕ} (hn : 8192 ≤ n) (hij : 8 < j) (hj : j ≤ n / 2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    2^17 * n^19 < (mass n 8)^8 := by
  let f (q : ℕ) := if 8%q = 0 then 8 else
    min 8 (5/q*(3*(q-1)-(q-1+8%q)) + (3*(5%q)-(q-1+8%q)))
  let g (p : ℕ) := ((List.range' 1 (Nat.log p 8)).map (fun d => f (p^d))).sum
  let B := ∏ p ∈ indices 8, p ^ g p
  let W := Nat.superFactorial 5 ^ 3 * 4 ^ 15
  let L := ∏ p ∈ indices 8, p ^ Nat.log p (top n 8 p)
  have hgain : 2^17 * 41000^8 < B * W := by decide +kernel
  have hf : ∀ q, f q ≤ 8 := by
    intro q
    unfold f
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hg (p : ℕ) (hp : p.Prime) (_ : p < 8) :
      g p ≤ ∑ d ∈ Ico 1 (Nat.log p (top n 8 p)+1), f (p^d) := by
    unfold g
    rw [← List.sum_toFinset (fun d => f (p^d)) (List.nodup_range' 1 (by decide)),
      List.toFinset_range'_1]
    have hl := log_peak (by omega : 8 ≤ n) hp
    apply sum_le_sum_of_subset
    intro d hd
    simp only [mem_Ico] at hd ⊢
    omega
  have hh : (n.choose 8 ^ 8 * B) * W ≤ (n^3)^15 * L^8 :=
    PowerSieve.clipped_factorial_gain (K:=5) (m:=8) (A:=15) hij (by omega : 2*j ≤ n)
      (by decide) (by decide) (by decide) (top n 8)
      (peak_le (by omega)) (fun _ hp _ hd hc => carry_peak (by omega) hp hd hc)
      f g hf (by intro q _ h; unfold f; rw [ite_eq_right h]; exact min_le_right _ _) hg hbad
  have hle : L ≤ mass n 8 := by
    apply prod_le_prod
    intro p hp
    exact Nat.pow_log_le_self p (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
  apply Nat.lt_of_mul_lt_mul_left (a := (n^3)^15)
  have hc := Nat.choose_pos (le_trans (by decide : 8 ≤ 8192) hn)
  calc
    _ = 2^17 * (n^8)^8 := by ring
    _ ≤ 2^17 * (41000 * n.choose 8)^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (choose_bound hn) _)
    _ = 2^17 * 41000^8 * (n.choose 8)^8 := by rw [mul_pow, mul_assoc]
    _ < B * W * (n.choose 8)^8 := Nat.mul_lt_mul_of_pos_right hgain (pow_pos hc _)
    _ = (n.choose 8 ^ 8 * B) * W := by ac_rfl
    _ ≤ (n^3)^15 * L^8 := hh
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)

theorem compare_middle {n j : ℕ} (hn : 8192 ≤ n) (hcrt : (mass n 8)^8 ≤ 2^17 * n^19)
    (hij : 8 < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  exact (lower hn hij hj hbad).not_ge hcrt

end Erdos699.Peaks.EightCRT
