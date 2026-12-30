module

public import Erdos699.EightAdaptDefs
public import Erdos699.EightFocusSelect

/-! # A heavy cell outside the chosen set -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Adapt
open Finset Slots Residual Solo
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 1000000000

def heavy (n j t s : ℕ) : Prop :=
  ∀ v w : Dir, Focus.wide v → Focus.wide w →
    n^76715 < cellMass n j t s (pair v w)^37000000

private theorem sum_bound (S : Finset (ℕ × ℕ)) :
    (∑ t ∈ range 8, ∑ s ∈ range (t+1), cost S t s) ≤ 37 := by
  have hall : (∑ t ∈ range 8, ∑ s ∈ range (t+1), Focus.jet t s / 3) = 37 := by
    decide +kernel
  rw [← hall]
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro s _
  unfold cost
  split
  · exact Nat.zero_le _
  exact le_rfl

private theorem aggregate {n j : ℕ} {S : Finset (ℕ × ℕ)} (hn : 0 < n) (V : Field)
    (h : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < cost S t s →
      cellMass n j t s V ^ 37000000 ≤ n^76715) :
    Focus.loss n j V (cost S) ^ 37000000 ≤ (n^76715)^37 := by
  apply le_trans _ (Nat.pow_le_pow_right (pow_pos hn 76715) (sum_bound S))
  rw [Focus.loss,← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro t ht
  rw [← prod_pow_eq_pow_sum,← prod_pow]
  apply prod_le_prod
  intro s hs
  rw [pow_right_comm]
  rcases Nat.eq_zero_or_pos (cost S t s) with hz|hz
  · rw [hz,pow_zero,pow_zero]
  exact Nat.pow_le_pow_left (h t s (mem_range.mp ht) (Nat.le_of_lt_succ (mem_range.mp hs)) hz) _

theorem select {n j : ℕ} {S : Finset (ℕ × ℕ)} (hn : 0 < n)
    (hl : ∀ V : Field, Focus.allowed V → n^76715 < Focus.loss n j V (cost S)^1000000) :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ (t,s) ∉ S ∧ 0 < Focus.jet t s / 3 ∧ heavy n j t s := by
  classical
  by_contra hno
  have pick (t s : ℕ) : ∃ W : Field, Focus.allowed W ∧
      (t < 8 → s ≤ t → 0 < cost S t s → cellMass n j t s W ^ 37000000 ≤ n^76715) := by
    by_cases hc : t < 8 ∧ s ≤ t ∧ 0 < cost S t s
    · obtain ⟨ht,hs,hc⟩ := hc
      unfold cost at hc
      split at hc
      · exact (Nat.lt_irrefl _ hc).elim
      rename_i hS
      have hh : ¬ heavy n j t s := fun h => hno ⟨t,s,ht,hs,hS,hc,h⟩
      unfold heavy at hh
      push Not at hh
      obtain ⟨v,w,hv,hw,hval⟩ := hh
      exact ⟨pair v w,Focus.allowed_pair hv hw,fun _ _ _ => hval⟩
    have h0 : Focus.wide (1,0) := by unfold Focus.wide; decide
    exact ⟨pair (1,0) (1,0),Focus.allowed_pair h0 h0,fun ht hs hx => (hc ⟨ht,hs,hx⟩).elim⟩
  choose W hw hW using pick
  let V : Field := fun t s u => W t s t s u
  have hv : Focus.allowed V := fun t s u ht hs hu => hw t s t s u ht hs hu
  have hle : Focus.loss n j V (cost S) ^ 37000000 ≤ (n^76715)^37 := by
    apply aggregate hn
    intro t s ht hs hx
    rw [cellMass_congr (V:=V) (W:=W t s) (t:=t) (s:=s) (fun _ _ => rfl)]
    exact hW t s ht hs hx
  have hlt := Nat.pow_lt_pow_left (hl V hv) (by decide : 37 ≠ 0)
  rw [show 37000000 = 1000000 * 37 by decide, pow_mul (Focus.loss n j V (cost S))] at hle
  exact hlt.not_ge hle

theorem strong {n j t s : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (ht : t < 8) (hs : s ≤ t) (hh : heavy n j t s) : s ∈ strongMarks n j t := by
  have hn : 0 < n := by omega
  have hv : Focus.wide (1,0) := by unfold Focus.wide; decide
  have hm : n^1997 < cellMass n j t s (pair (1,0) (1,0))^1000000 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 37 ≠ 0)).mp
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_le_pow_right hn (by decide : 1997*37 ≤ 76715)).trans_lt (hh _ _ hv hv)
  have he : (unhit n j t s (pair (1,0) (1,0))).Nonempty := by
    by_contra h
    have hd := mass_dvd_unhit n j t s (pair (1,0) (1,0))
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty] at hd
    rw [Nat.eq_one_of_dvd_one hd,one_pow] at hm
    exact hm.not_ge (Nat.one_le_pow _ _ hn)
  obtain ⟨p,hp⟩ := he
  refine mem_filter.mpr ⟨mark_of_missed (by omega) ht hs hp,?_⟩
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n-t))
    (mass_dvd_gcd n j t s (pair (1,0) (1,0)))
  exact hm.trans_le (Nat.pow_le_pow_left hle _)

end Erdos699.Peaks.Eight.Quint.Pencil.Adapt
