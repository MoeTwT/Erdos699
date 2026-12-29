module

public import Erdos699.EightMultiPower
public import Erdos699.EightMorePoints
public import Erdos699.EightMoreSingle
public import Erdos699.EightWideLine
public import Erdos699.EightDoubleResidual
import all Erdos699.EightFiveSection

/-!
# Orders forced on the four free rows and on their complement

The same contact argument applies to a free row (degree 45), to the
union of all occupied rows (degree 50), and to single smooth marks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Multi
open MvPolynomial Finset ShortSpan
open Solo (strongMarks strongCount)

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

structure Curve (n j : ℕ) (F : Biv) (μ : GridPt → ℕ) : Prop where
  prime : Prime F
  lo : 6 ≤ F.totalDegree
  hi : F.totalDegree ≤ 9
  height : ∀ d, (F.coeff d).natAbs ≤ 2^4000
  root : eval ![(n:ℤ),(j:ℤ)] F = 0
  upper : ∀ p ∈ points n j, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p
  lower : ∀ p ∈ points n j, ∀ d : Exp2, d 0 + d 1 < μ p → (shiftAt (center p) F).coeff d = 0
  pos : ∀ p ∈ points n j, 0 < μ p
  nine : F.totalDegree = 9 → ∀ p ∈ points n j, 2 ≤ μ p

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem curve_exists (hcount : strongCount n j ≤ 21) :
    ∃ F μ, Curve n j F μ := by
  obtain ⟨F,ha,lo,hi,bf,hz,hF⟩ := decic_prime hij hj hbad hcount hr
  have hi' : F.totalDegree ≤ 9 := by
    by_contra! h
    exact ten_impossible hij hj hbad hcount ha (le_antisymm hi h) bf hF
  choose μ hm hv using fun p : GridPt => local_order ha.ne_zero (center p)
  refine ⟨F,μ,ha,lo,hi',bf,hF,fun p _ => hm p,fun p _ => hv p,?_,?_⟩
  · intro p hp
    exact positive_order (hz p.1 (mem_points.mp hp).1 p.2 (mem_points.mp hp).2) (hm p)
  · intro he p hp
    by_contra! h
    obtain ⟨e,he',hle⟩ := hm p
    have hs : p ∈ simple_points n j F := mem_simple_points.mpr ⟨hp,e,he',hle.trans (by omega)⟩
    rw [nine_no_simple hij hj hbad hcount ha he bf hF] at hs
    exact notMem_empty _ hs

variable {F : Biv} {μ : GridPt → ℕ} (c : Curve n j F μ)
include c

omit hij hj hbad hr c in
private theorem gap {d s : ℕ} (lo : 6 ≤ d) (hi : d ≤ 9) :
    (s < d → 46*s + 9 ≤ triangle 45 - triangle (45-d)) ∧
    (s ≤ d → 46*s + 9 ≤ triangle 50 - triangle (50-d)) := by
  have h : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> unfold triangle <;> omega

omit hr in
private theorem combined {P : Finset GridPt} (hp : P ⊆ points n j) (hc : P.card ≤ 12)
    (hμ : ∑ p ∈ P, μ p ≤ F.totalDegree) {b L : ℕ} (hb : 10 ≤ b) (hb' : b ≤ 59)
    (hg : 46*(∑ p ∈ P, μ p) + 9 ≤ triangle b - triangle (b-F.totalDegree))
    (hL : 90000 + b*1000000 ≤ L*46) :
    (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2))^1000000 < n^L := by
  have df := c.hi.trans (by decide : 9 ≤ 10)
  refine product_bound (k:=45) (large hij hj hbad) hij hj c.prime df c.height c.root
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
    (b:=45) (L:=984023) (by decide) (by decide) ((gap c.lo c.hi).1 h) (by decide)
  exact h1.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_add_right _ _)).trans
    (rowPoints_weight hij hj hbad hr ht).le)

theorem occupied_more :
    F.totalDegree + 1 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s) := by
  rw [← occupiedPoints_sum]
  by_contra! h
  have h' := Nat.lt_succ_iff.mp h
  exact (occupiedPoints_weight hij hj hbad hr).not_ge
    (combined hij hj hbad c (occupiedPoints_subset n j) (occupiedPoints_le hij hj hbad)
      h' (b:=50) (L:=1098870) (by decide) (by decide) ((gap c.lo c.hi).2 h') (by decide)).le

end Erdos699.Peaks.Eight.Quint.Multi
