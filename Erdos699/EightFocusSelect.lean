module

public import Erdos699.EightFocusGlobal
public import Erdos699.EightLiftTable

/-! # One of the fourteen active cells defeats every pair of bounded directions

Weights now depend on both coordinates. The choices can still be
made independently, and the selected cell is fixed before either
direction is specified.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Focus
open Finset Slots Residual Solo
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 1000000000

theorem allowed_pair {v w : Dir} (hv : wide v) (hw : wide w) : allowed (pair v w) := by
  intro t s u _ _ _
  unfold pair
  split <;> assumption

private theorem aggregate {n j : ℕ} (V : Field)
    (h : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < cost t s →
      cellMass n j t s V ^ 21000000 ≤ n^76715) :
    (∏ t ∈ range 8, ∏ s ∈ range (t+1), cellMass n j t s V ^ (cost t s))^21000000 ≤
      (n^76715)^21 := by
  rw [← sum_cost,← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro t ht
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro s hs
  rw [pow_right_comm]
  rcases Nat.eq_zero_or_pos (cost t s) with hz|hz
  · rw [hz,pow_zero,pow_zero]
  exact Nat.pow_le_pow_left (h t s (mem_range.mp ht) (Nat.le_of_lt_succ (mem_range.mp hs)) hz) _

def heavy (n j t s : ℕ) : Prop :=
  ∀ v w : Dir, wide v → wide w → n^76715 < cellMass n j t s (pair v w)^21000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem heavy_cell : ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < cost t s ∧ heavy n j t s := by
  classical
  by_contra hno
  have pick (t s : ℕ) : ∃ W : Field, allowed W ∧
      (t < 8 → s ≤ t → 0 < cost t s → cellMass n j t s W ^ 21000000 ≤ n^76715) := by
    by_cases hc : t < 8 ∧ s ≤ t ∧ 0 < cost t s
    · have hh : ¬heavy n j t s := fun h => hno ⟨t,s,hc.1,hc.2.1,hc.2.2,h⟩
      unfold heavy at hh
      push Not at hh
      obtain ⟨v,w,hv,hw,hval⟩ := hh
      exact ⟨pair v w,allowed_pair hv hw,fun _ _ _ => hval⟩
    exact ⟨pair (1,0) (1,0),allowed_pair (by unfold wide; decide) (by unfold wide; decide),
      fun ht hs hx => (hc ⟨ht,hs,hx⟩).elim⟩
  choose W hw hW using pick
  let V : Field := fun t s u => W t s t s u
  have hv : allowed V := fun t s u ht hs hu => hw t s t s u ht hs hu
  have hle : loss n j V cost ^ 21000000 ≤ (n^76715)^21 := by
    unfold loss
    apply aggregate
    intro t s ht hs hx
    rw [cellMass_congr (V:=V) (W:=W t s) (t:=t) (s:=s) (fun _ _ => rfl)]
    exact hW t s ht hs hx
  have hlt := Nat.pow_lt_pow_left (loss_bound hij hj hbad hr V hv) (by decide : 21 ≠ 0)
  rw [show 21000000 = 1000000 * 21 by decide, pow_mul (loss n j V cost)] at hle
  exact hlt.not_ge hle

omit hij hj hbad hr in
theorem strict {t s : ℕ} (hn : 0 < n) (h : heavy n j t s) {v w : Dir}
    (hv : wide v) (hw : wide w) : n^3653 < cellMass n j t s (pair v w)^1000000 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 21 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_right hn (by decide : 3653*21 ≤ 76715)).trans_lt (h v w hv hw)

omit hij hj hbad hr in
theorem resists_of_heavy {t s : ℕ} (hn : 0 < n) (h : heavy n j t s) :
    resists n j t s := by
  have wide_of_small (v : Dir) (hv : small v) : wide v :=
    ⟨hv.1,hv.2.1.trans (by decide),hv.2.2.trans (by decide)⟩
  intro v w hv hw
  have hl := Nat.pow_lt_pow_left (strict hn h (wide_of_small v hv) (wide_of_small w hw))
    (by decide : 44 ≠ 0)
  rw [← pow_mul,← pow_mul] at hl
  exact (Nat.pow_le_pow_right hn (by decide : 89841 ≤ 3653*44)).trans_lt hl

theorem active_strong :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < LiftDigit.Joint76.need t s ∧
      s ∈ strongMarks n j t ∧ heavy n j t s := by
  obtain ⟨t,s,ht,hs,hc,h⟩ := heavy_cell hij hj hbad hr
  have ht' := mem_range.mpr ht
  have hs' := mem_range.mpr (Nat.lt_succ_of_le hs)
  have ha := (LiftDigit.Joint76.active t ht' s hs').mpr ((inside_iff t ht' s hs').mp hc)
  have hn : 0 < n := by omega
  have hv : small (1,0) := by unfold small; decide
  have hh := resists_of_heavy hn h
  obtain ⟨p,hp⟩ := exists_missed hn hh hv hv
  refine ⟨t,s,ht,hs,ha,mem_filter.mpr ⟨mark_of_missed (by omega) ht hs hp,?_⟩,h⟩
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n-t))
    (mass_dvd_gcd n j t s (pair (1,0) (1,0)))
  exact (Nat.pow_le_pow_right hn (by decide : 1997 ≤ 2041)).trans_lt
    ((mass_strict hn hh hv hv).trans_le (Nat.pow_le_pow_left hle _))

omit hbad in
theorem active_exclusion (hc : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < LiftDigit.Joint76.need t s →
    s ∈ strongMarks n j t → ∃ v w : Dir, wide v ∧ wide w ∧
      cellMass n j t s (pair v w) ^ 21000000 ≤ n^76715) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hf
  obtain ⟨t,s,ht,hs,ha,hm,hh⟩ := active_strong hij hj hf hr
  obtain ⟨v,w,hv,hw,hle⟩ := hc t s ht hs ha hm
  exact (hh v w hv hw).not_ge hle

end Erdos699.Peaks.Eight.Quint.Pencil.Focus
