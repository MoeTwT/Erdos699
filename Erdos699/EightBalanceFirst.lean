module

public import Erdos699.EightBalanceCorner
public import Erdos699.EightBalanceContact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # When a single simple mark cannot carry a row -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Balance
open MvPolynomial Finset ShortSpan Multi
open Solo (strongMarks strong_one)

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (c : PrimeCurve n j F μ)
include hij hj hbad c

private theorem contact {m : ℕ} {p : GridPt} (hp : p ∈ points n j) (hm : μ p ≤ m)
    {b k L : ℕ} (hb : 10 ≤ b) (hb' : b ≤ 59) (hk : m ≤ k) (hk' : k ≤ 180)
    (hg : (k+1)*m + 9 ≤ Multi.triangle b - Multi.triangle (b-F.totalDegree))
    (hL : 90000 + b*1000000 ≤ L*(k+1)) :
    (Nat.gcd (n-p.1) (j-p.2))^1000000 < n^L := by
  have ht : Multi.triangle k ≤ 17500 :=
    (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hk' 1)
      (Nat.add_le_add_right hk' 2))).trans (by decide)
  have hh := product_bound (P:={p}) (k:=k) (μ:=fun _ => m) (large hij hj hbad) hij hj c.prime
    c.hi c.height c.root
    (by intro q hq; obtain rfl := mem_singleton.mp hq; exact point_bounds hij hj hbad _ hp)
    (by
      obtain ⟨d,hd,hle⟩ := c.upper p hp
      intro q hq; obtain rfl := mem_singleton.mp hq; exact ⟨d,hd,hle.trans hm⟩)
    (c.hi.trans hb) hb' (fun _ _ => hk) (by simpa using ht) (by simpa using hg)
    (by rw [card_singleton]; clear * - hk'; omega) hL
  simpa only [prod_singleton] using hh

include hr

private theorem at_least_two {t L b k : ℕ} (ht : t < 8) (hn : ¬ singleBelow n j t L)
    (hb : 10 ≤ b) (hb' : b ≤ 59) (hk : 1 ≤ k) (hk' : k ≤ 180)
    (hg : (k+1) + 9 ≤ Multi.triangle b - Multi.triangle (b-F.totalDegree))
    (hL : 90000 + b*1000000 ≤ L*(k+1)) :
    2 ≤ ∑ s ∈ strongMarks n j t, μ (t,s) := by
  by_contra! h
  have hc : (strongMarks n j t).card ≤ ∑ s ∈ strongMarks n j t, μ (t,s) := by
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum (s:=strongMarks n j t) (f:=fun _ => 1) (g:=fun s => μ (t,s))
        fun s hs => c.pos (t,s) (mem_points.mpr ⟨ht,hs⟩))
  obtain ⟨s,hs⟩ := card_eq_one.mp (le_antisymm (hc.trans (Nat.le_of_lt_succ h))
    (strong_one hij hj hbad hr ht))
  rw [hs,sum_singleton] at h
  have hp : (t,s) ∈ points n j := mem_points.mpr ⟨ht,by simp [hs]⟩
  exact hn ⟨s,hs,contact (m:=1) hij hj hbad c hp (Nat.le_of_lt_succ h) hb hb' hk hk' (by simpa using hg) hL⟩

theorem origin (hd : 7 ≤ F.totalDegree) (hi : F.totalDegree ≤ 9) :
    2 ≤ ∑ s ∈ strongMarks n j 0, μ (0,s) := by
  apply at_least_two hij hj hbad hr c (b:=28) (k:=171) (by decide)
    (no_single_seven hij hj hbad hr) (by decide) (by decide) (by decide) (by decide) _ (by decide)
  have h := hi
  rcases (show F.totalDegree = 7 ∨ F.totalDegree = 8 ∨ F.totalDegree = 9 by omega) with h|h|h <;>
    rw [h] <;> decide


theorem first_four (hd : F.totalDegree = 8) :
    4 ≤ (∑ s ∈ strongMarks n j 0, μ (0,s)) + ∑ s ∈ strongMarks n j 1, μ (1,s) := by
  have ha := origin hij hj hbad hr c (by omega) (by omega)
  rcases first_pair hij hj hbad hr with h|h
  · have hb := at_least_two hij hj hbad hr c (b:=26) (k:=176) (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by rw [hd]; decide) (by decide)
    omega
  have hb : 1 ≤ ∑ s ∈ strongMarks n j 1, μ (1,s) := by
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (strong_one hij hj hbad hr (by decide : 1 < 8))
    exact (c.pos (1,s) (mem_points.mpr ⟨(by decide : 1 < 8),hs⟩)).trans_le
      (single_le_sum (f:=fun u => μ (1,u)) (fun _ _ => Nat.zero_le _) hs)
  by_contra! hc
  have h0 : (strongMarks n j 0).card ≤ 1 := by
    rw [← rowPoints_card]
    exact rowPoints_le hij hj hbad (by decide)
  obtain ⟨s,hs⟩ := card_eq_one.mp (le_antisymm h0 (strong_one hij hj hbad hr (by decide)))
  rw [hs,sum_singleton] at hc
  have hp : (0,s) ∈ points n j := mem_points.mpr ⟨(by decide : 0 < 8),by simp [hs]⟩
  exact h ⟨s,hs,contact hij hj hbad c hp (by omega : μ (0,s) ≤ 2) (b:=49) (k:=180)
    (by decide) (by decide) (by decide) (by decide) (by rw [hd]; decide) (by decide)⟩

end Erdos699.Peaks.Eight.Quint.Balance
