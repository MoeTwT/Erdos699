module

public import Erdos699.EightBalanceCurve
public import Erdos699.EightSoloNoQuartic

/-!
# Fifty-four orders of simultaneous contact

The 22 marks leave at most eight on the occupied rows. The smaller
local system fits the existing height budget through degree ten.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Balance
open MvPolynomial Finset ShortSpan Multi
open Solo (strongMarks strongCount)

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr


theorem occupied_eight (hcount : strongCount n j = 22) : (occupiedPoints n j).card ≤ 8 := by
  have he := occupiedPoints_sum (fun _ => 1) n j
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [Solo.strong_split] at hcount
  have hl := Solo.fourteen_free hij hj hbad hr
  omega

variable {F : Biv} {μ : GridPt → ℕ} (c : PrimeCurve n j F μ)
include c

omit hij hj hbad hr c in
private theorem gap {d s : ℕ} (lo : 6 ≤ d) (hi : d ≤ 10) :
    (s < d → 54*s + 9 ≤ Multi.triangle 53 - Multi.triangle (53-d)) ∧
    (s ≤ d → 54*s + 9 ≤ Multi.triangle 59 - Multi.triangle (59-d)) := by
  have h : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> unfold Multi.triangle <;> omega

omit hr in
private theorem combined {P : Finset GridPt} (hp : P ⊆ points n j) (hc : P.card ≤ 8)
    (hμ : ∑ p ∈ P, μ p ≤ F.totalDegree) {b L : ℕ} (hb : 10 ≤ b) (hb' : b ≤ 59)
    (hg : 54*(∑ p ∈ P, μ p) + 9 ≤ Multi.triangle b - Multi.triangle (b-F.totalDegree))
    (hL : 90000 + b*1000000 ≤ L*54) :
    (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2))^1000000 < n^L := by
  have df := c.hi
  refine product_bound (k:=53) (large hij hj hbad) hij hj c.prime df c.height c.root
    (fun p hq => point_bounds hij hj hbad _ (hp hq)) (μ:=μ) (fun p hq => c.upper _ (hp hq))
    (df.trans hb) hb' ?_ ?_ hg ?_ hL
  · intro p hq
    exact (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) hq).trans
      (hμ.trans (df.trans (by decide)))
  · exact (Nat.mul_le_mul_right _ hc).trans (by decide)
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hc)).trans (by decide)

theorem free_full {t : ℕ} (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :
    (∑ s ∈ strongMarks n j t, μ (t,s)) = F.totalDegree := by
  have ht' : t < 8 := by simp at ht; omega
  refine le_antisymm (Wide.vertical_order_le c.prime rfl ((by decide : 2 ≤ 6).trans c.lo)
    t _ (fun s => μ (t,s)) (fun s hs => c.lower (t,s) (mem_points.mpr ⟨ht',hs⟩))) ?_
  rw [← rowPoints_sum]
  by_contra! h
  have h1 := combined hij hj hbad c (rowPoints_subset ht')
    ((rowPoints_le hij hj hbad ht').trans (by omega)) h.le
    (b:=53) (L:=984023) (by decide) (by decide) ((gap c.lo c.hi).1 h) (by decide)
  exact h1.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_add_right _ _)).trans
    (rowPoints_weight hij hj hbad hr ht).le)

theorem occupied_more (hcount : strongCount n j = 22) :
    F.totalDegree + 1 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s) := by
  rw [← occupiedPoints_sum]
  by_contra! h
  have h' := Nat.lt_succ_iff.mp h
  exact (occupiedPoints_weight hij hj hbad hr).not_ge
    (combined hij hj hbad c (occupiedPoints_subset n j) (occupied_eight hij hj hbad hr hcount)
      h' (b:=59) (L:=1098870) (by decide) (by decide) ((gap c.lo c.hi).2 h') (by decide)).le

end Erdos699.Peaks.Eight.Quint.Balance
