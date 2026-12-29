module

public import Erdos699.EightGenusAtMarks
public import Erdos699.EightFreeShape
import Mathlib.Tactic.ClearExcept

/-!
# A low degree equation needs at least seventeen free marks

Use chord parameters 3, 2, 1 on rows 0, 1, 2 and 4 on the free rows.
The fifth row may be discarded. No bound on the occupied support is needed.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset ShortSpan Nine Solo TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

private theorem numerical {d a b c e : ℕ}
    (hl : 16 ≤ d) (hh : d ≤ 20) (hs : HighOrders d ⟨a,b,c,e⟩)
    (hx : 32*d + 6*c + 4*b + 2*e ≤ (d-1)*(d-2) + 350) : False := by
  have h : d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [HighOrders,Quad.LE] at hs <;> omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem equation_free {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    17 ≤ (freeSet n j).card := by
  by_contra! hlt
  have hl := sixteen hij hj hbad hr c
  have ho := (limits5102 c hij hj hbad hr).orders ((by decide : 14 ≤ 16).trans hl) c.hi
  have hn : (n,j) ∉ points n j := fun h =>
    (not_lt_of_ge (hij.le.trans (hj.trans (Nat.div_le_self _ _)))) (mem_points.mp h).1
  have he := genus_bound (μ:=μ) c.prime ((by decide : 2 ≤ 16).trans hl)
    hn c.root (fun p _ => c.lower p)
  let r := restrictOrder n j μ
  let cost := fun t => ∑ s ∈ strongMarks n j t, μ (t,s) * (μ (t,s)-1) / 2
  have ht : (∑ i ∈ range 8, cost i) ≤ (F.totalDegree-1)*(F.totalDegree-2)/2 := by
    rw [points_sum] at he
    exact he
  have hch (t k : ℕ) (h : t < 8) :
      2*k*sectionOrder r t ≤ 2*cost t + (rowPoints n j t).card*(k*(k+1)) := by
    rw [masked (μ:=μ) h hij hj hbad, rowPoints_sum,rowPoints_card,mul_sum]
    refine (sum_le_sum fun s _ => integer_chord (μ (t,s)) k).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  have hf := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  have hfree (t : ℕ) (h : t ∈ frees) :
      8*F.totalDegree ≤ 2*cost t + (rowPoints n j t).card*20 := by
    have hb := hch t 4 (by simp [frees] at h;omega)
    change 8 * sectionOrder (restrictOrder n j μ) t ≤ _ at hb
    rw [hf t h] at hb
    exact hb
  have h3 := hfree 3 (by decide)
  have h4 := hfree 4 (by decide)
  have h6 := hfree 6 (by decide)
  have h7 := hfree 7 (by decide)
  have h0 := hch 0 3 (by decide)
  have h1 := hch 1 2 (by decide)
  have h2 := hch 2 1 (by decide)
  have b0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have b1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have b2 := rowPoints_le hij hj hbad (by decide : 2 < 8)
  rw [f_card] at hlt
  simp only [sum_range_succ,sum_range_zero] at ht
  apply numerical hl c.hi (a:=sectionOrder r 5) (b:=sectionOrder r 1)
    (c:=sectionOrder r 0) (e:=sectionOrder r 2) ho
  clear * - ht h0 h1 h2 h3 h4 h6 h7 b0 b1 b2 hlt
  omega

theorem no_root_of_small_free (hc : (freeSet n j).card ≤ 16) : ¬ Root20 n j := by
  rintro ⟨G,hg,hd,hb,hz⟩
  obtain ⟨F,μ,c,_⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg hd
    (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  exact Nat.not_lt_of_ge hc (equation_free hij hj hbad hr c)

end Erdos699.Peaks.Eight.Quint.Geo.High
