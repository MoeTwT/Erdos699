module

public import Erdos699.EightTrioGlobal
public import Erdos699.EightFocusSelect

/-! # A single mark missed by every triple of directions

The simultaneous choice argument now uses 24 units of weight
on the cells described by positive_cells.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil.Trio
open Finset Slots Residual Solo
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 1000000000

def triple (v w z : Dir) : Field := fun _ _ i =>
  if i = 0 then v else if i = 1 then w else z

theorem allowed_triple {v w z : Dir}
    (hv : Focus.wide v) (hw : Focus.wide w) (hz : Focus.wide z) :
    allowed (triple v w z) := by
  intro t s i _ _ _
  unfold triple
  split
  · assumption
  split <;> assumption

private theorem aggregate {n j : ℕ} (V : Field)
    (h : ∀ t s : ℕ, t < 8 → s ≤ t → 0 < cost t s →
      amount n j t s V ^ 24000000 ≤ n^117613) :
    (∏ t ∈ range 8, ∏ s ∈ range (t+1), amount n j t s V ^ (cost t s))^24000000 ≤
      (n^117613)^24 := by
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
  ∀ v w z : Dir, Focus.wide v → Focus.wide w → Focus.wide z → n^117613 < amount n j t s (triple v w z)^24000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem heavy_cell : ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < cost t s ∧ heavy n j t s := by
  classical
  by_contra hno
  have pick (t s : ℕ) : ∃ W : Field, allowed W ∧
      (t < 8 → s ≤ t → 0 < cost t s → amount n j t s W ^ 24000000 ≤ n^117613) := by
    by_cases hc : t < 8 ∧ s ≤ t ∧ 0 < cost t s
    · have hh : ¬heavy n j t s := fun h => hno ⟨t,s,hc.1,hc.2.1,hc.2.2,h⟩
      unfold heavy at hh
      push Not at hh
      obtain ⟨v,w,z,hv,hw,hz,hval⟩ := hh
      exact ⟨triple v w z,allowed_triple hv hw hz,fun _ _ _ => hval⟩
    exact ⟨triple (1,0) (1,0) (1,0),allowed_triple (by unfold Focus.wide; decide)
      (by unfold Focus.wide; decide) (by unfold Focus.wide; decide),
      fun ht hs hx => (hc ⟨ht,hs,hx⟩).elim⟩
  choose W hw hW using pick
  let V : Field := fun t s u => W t s t s u
  have hv : allowed V := fun t s u ht hs hu => hw t s t s u ht hs hu
  have hle : loss n j V ^ 24000000 ≤ (n^117613)^24 := by
    unfold loss
    apply aggregate
    intro t s ht hs hx
    rw [amount_congr (V:=V) (W:=W t s) (t:=t) (s:=s) (fun _ _ => rfl)]
    exact hW t s ht hs hx
  have hlt := Nat.pow_lt_pow_left (loss_bound hij hj hbad hr V hv) (by decide : 24 ≠ 0)
  rw [show 24000000 = 1000000 * 24 by decide, pow_mul (loss n j V)] at hle
  exact hlt.not_ge hle

omit hij hj hbad hr in
theorem strict {t s : ℕ} (hn : 0 < n) (h : heavy n j t s) {v w z : Dir}
    (hv : Focus.wide v) (hw : Focus.wide w) (hz : Focus.wide z) :
    n^4900 < amount n j t s (triple v w z)^1000000 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 24 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_right hn (by decide : 4900*24 ≤ 117613)).trans_lt (h v w z hv hw hz)

omit hij hj hbad hr in
theorem drop_last {n j t s : ℕ} (v w z : Dir) :
    amount n j t s (triple v w z) ∣ cellMass n j t s (pair v w) := by
  apply prod_dvd_prod_of_dvd
  intro p _
  apply pow_dvd_pow
  apply Nat.sub_le_sub_left
  apply Nat.findGreatest_mono_left
  intro r h
  rcases h with hr|⟨i,hi,hc,hd⟩
  · exact Or.inl hr
  have h' : pair v w t s i = triple v w z t s i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  rw [h'] at hc hd
  exact Or.inr ⟨i,by omega,hc,hd⟩

omit hij hj hbad hr in
theorem pair_bound {n j t s : ℕ} (hn : 0 < n) (h : heavy n j t s) : Focus.heavy n j t s := by
  intro v w hv hw
  have hdiv := Nat.le_of_dvd (cellMass_pos n j t s (pair v w)) (drop_last v w w)
  have hh := (strict hn h hv hw hw).trans_le (Nat.pow_le_pow_left hdiv _)
  have hl := Nat.pow_lt_pow_left hh (by decide : 21 ≠ 0)
  rw [← pow_mul,← pow_mul] at hl
  exact (Nat.pow_le_pow_right hn (by decide : 76715 ≤ 4900*21)).trans_lt hl

theorem triple_strong :
    ∃ t s : ℕ, t < 8 ∧ s ≤ t ∧ 0 < cost t s ∧
      s ∈ strongMarks n j t ∧ heavy n j t s := by
  obtain ⟨t,s,ht,hs,hc,h⟩ := heavy_cell hij hj hbad hr
  have hn : 0 < n := by omega
  have hv : small (1,0) := by unfold small; decide
  have hh := Focus.resists_of_heavy hn (pair_bound hn h)
  obtain ⟨p,hp⟩ := exists_missed hn hh hv hv
  refine ⟨t,s,ht,hs,hc,mem_filter.mpr ⟨mark_of_missed (by omega) ht hs hp,?_⟩,h⟩
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n-t))
    (mass_dvd_gcd n j t s (pair (1,0) (1,0)))
  exact (Nat.pow_le_pow_right hn (by decide : 1997 ≤ 2041)).trans_lt
    ((mass_strict hn hh hv hv).trans_le (Nat.pow_le_pow_left hle _))

end Erdos699.Peaks.Eight.Quint.Pencil.Trio
