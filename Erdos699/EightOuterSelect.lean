module

public import Erdos699.EightOuterGlobal
public import Erdos699.EightFocusSlopes

/-! # A second strong mark outside the original fourteen cells -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Outer
open Finset Slots Residual Solo
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option exponentiation.threshold 1000000000

private theorem aggregate {n j : ℕ} (V : Field)
    (h : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < cost t s →
      cellMass n j t s V ^ 20000000 ≤ n^124653) :
    (∏ t ∈ range 8, ∏ s ∈ range (t+1), cellMass n j t s V ^ (cost t s))^20000000 ≤
      (n^124653)^20 := by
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
  ∀ v w : Dir, Focus.wide v → Focus.wide w → n^124653 < cellMass n j t s (pair v w)^20000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem heavy_cell : ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < cost t s ∧ heavy n j t s := by
  classical
  by_contra hno
  have pick (t s : ℕ) : ∃ W : Field, Focus.allowed W ∧
      (t < 8 → s ≤ t → 0 < cost t s → cellMass n j t s W ^ 20000000 ≤ n^124653) := by
    by_cases hc : t < 8 ∧ s ≤ t ∧ 0 < cost t s
    · have hh : ¬heavy n j t s := fun h => hno ⟨t,s,hc.1,hc.2.1,hc.2.2,h⟩
      unfold heavy at hh
      push Not at hh
      obtain ⟨v,w,hv,hw,hval⟩ := hh
      exact ⟨pair v w,Focus.allowed_pair hv hw,fun _ _ _ => hval⟩
    exact ⟨pair (1,0) (1,0),Focus.allowed_pair (by unfold Focus.wide; decide) (by unfold Focus.wide; decide),
      fun ht hs hx => (hc ⟨ht,hs,hx⟩).elim⟩
  choose W hw hW using pick
  let V : Field := fun t s u => W t s t s u
  have hv : Focus.allowed V := fun t s u ht hs hu => hw t s t s u ht hs hu
  have hle : Focus.loss n j V cost ^ 20000000 ≤ (n^124653)^20 := by
    unfold Focus.loss
    apply aggregate
    intro t s ht hs hx
    rw [cellMass_congr (V:=V) (W:=W t s) (t:=t) (s:=s) (fun _ _ => rfl)]
    exact hW t s ht hs hx
  have hlt := Nat.pow_lt_pow_left (loss_bound hij hj hbad hr V hv) (by decide : 20 ≠ 0)
  rw [show 20000000 = 1000000 * 20 by decide, pow_mul (Focus.loss n j V cost)] at hle
  exact hlt.not_ge hle

omit hij hj hbad hr in
theorem strict {t s : ℕ} (hn : 0 < n) (h : heavy n j t s) {v w : Dir}
    (hv : Focus.wide v) (hw : Focus.wide w) : n^6232 < cellMass n j t s (pair v w)^1000000 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_right hn (by decide : 6232*20 ≤ 124653)).trans_lt (h v w hv hw)

omit hij hj hbad hr in
theorem implies_focus {t s : ℕ} (hn : 0 < n) (h : heavy n j t s) : Focus.heavy n j t s := by
  intro v w hv hw
  exact (Nat.pow_le_pow_right hn (by decide : 76715 ≤ 124653)).trans_lt
    ((h v w hv hw).trans_le (Nat.pow_le_pow_right (cellMass_pos _ _ _ _ _)
      (by decide : 20000000 ≤ 21000000)))

theorem outer_strong :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ region t s ∧ ¬0 < LiftDigit.Joint76.need t s ∧
      s ∈ strongMarks n j t ∧ heavy n j t s := by
  obtain ⟨t,s,ht,hs,hc,h⟩ := heavy_cell hij hj hbad hr
  have ht' := mem_range.mpr ht
  have hs' := mem_range.mpr (Nat.lt_succ_of_le hs)
  have ha := (positive_cells t ht' s hs').mp hc
  have hno := mt (LiftDigit.Joint76.active t ht' s hs').mp (separate ht hs hc)
  have hn : 0 < n := by omega
  have hv : small (1,0) := by unfold small; decide
  have hh := Focus.resists_of_heavy hn (implies_focus hn h)
  obtain ⟨p,hp⟩ := exists_missed hn hh hv hv
  refine ⟨t,s,ht,hs,ha,hno,mem_filter.mpr ⟨mark_of_missed (by omega) ht hs hp,?_⟩,h⟩
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n-t))
    (mass_dvd_gcd n j t s (pair (1,0) (1,0)))
  exact (Nat.pow_le_pow_right hn (by decide : 1997 ≤ 2041)).trans_lt
    ((mass_strict hn hh hv hv).trans_le (Nat.pow_le_pow_left hle _))

theorem two_distinct :
    ∃ t s a b : ℕ, t < 8 ∧ s ≤ t ∧ a < 8 ∧ b ≤ a ∧ (t,s) ≠ (a,b) ∧
      0 < LiftDigit.Joint76.need t s ∧ region a b ∧
      s ∈ strongMarks n j t ∧ b ∈ strongMarks n j a ∧ Focus.heavy n j t s ∧ heavy n j a b := by
  obtain ⟨t,s,ht,hs,hc,hm,h⟩ := Focus.active_strong hij hj hbad hr
  obtain ⟨a,b,ha,hb,hreg,hno,hm',h'⟩ := outer_strong hij hj hbad hr
  refine ⟨t,s,a,b,ht,hs,ha,hb,?_,hc,hreg,hm,hm',h,h'⟩
  intro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hno hc

end Erdos699.Peaks.Eight.Quint.Pencil.Outer
