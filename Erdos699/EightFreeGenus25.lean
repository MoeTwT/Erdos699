module

public import Erdos699.EightHighEighteen
public import Erdos699.EightRefinedEighteen
public import Erdos699.EightFreeGenus
import Mathlib.Tactic.ClearExcept

/-!
# With twenty-five marks and a small equation, at least eighteen marks are free

Apply the integral chord inequality twice. On rows 0,1,2,5 use
parameters 4,2,2,2 for the first inequality and 4,3,2,2 for the second.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial Finset ShortSpan Nine Solo TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000

private theorem numerical25 {d a b c e : ℕ}
    (hl : 18 ≤ d) (hh : d ≤ 20) (hs : HighOrders d ⟨a,b,c,e⟩)
    (hz : d = 18 → 4 ≤ c)
    (hx : 32*d + 4*(a+b+c+e) + 4*c ≤ (d-1)*(d-2) + 402)
    (hy : 32*d + 4*(a+b+c+e) + 4*c + 2*b ≤ (d-1)*(d-2) + 414) : False := by
  have h : d = 18 ∨ d = 19 ∨ d = 20 := by omega
  rcases h with rfl|rfl|rfl <;> simp only [HighOrders,Quad.LE] at hs <;> omega

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem equation_free25 (hc : strongCount n j = 25) {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    18 ≤ (freeSet n j).card := by
  by_contra! hlt
  have hcard : (freeSet n j).card = 17 := by
    have := equation_free hij hj hbad hr c
    omega
  have occ : (occupiedPoints n j).card = 8 := by
    have hn : (freeSet n j).card + (occupiedPoints n j).card = 25 := by
      rw [← card_union_of_disjoint (free_rows_split n j),free_rows_union,points_card,hc]
    omega
  have counts : (rowPoints n j 0).card + (rowPoints n j 1).card +
      (rowPoints n j 2).card + (rowPoints n j 5).card = 8 := by
    have hs := occupiedPoints_sum (fun _ => 1) n j
    simpa [rowPoints_card,occ,add_assoc] using hs.symm
  have hl := eighteen hij hj hbad hr c
  have ho := (limits5102 c hij hj hbad hr).orders ((by decide : 14 ≤ 18).trans hl) c.hi
  have hn : (n,j) ∉ points n j := fun h =>
    (not_lt_of_ge (hij.le.trans (hj.trans (Nat.div_le_self _ _)))) (mem_points.mp h).1
  have he := genus_bound (μ:=μ) c.prime ((by decide : 2 ≤ 18).trans hl)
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
  have h0 := hch 0 4 (by decide)
  have h1 := hch 1 2 (by decide)
  have h1b := hch 1 3 (by decide)
  have h5 := hch 5 2 (by decide)
  have h2 := hch 2 2 (by decide)
  have b0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have b1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  rw [f_card] at hlt
  simp only [sum_range_succ,sum_range_zero] at ht
  have hmin (hd : F.totalDegree = 18) : 4 ≤ sectionOrder r 0 := by
    have hz := refined18 c hij hj hbad hr hd hc.le
    change 4 ≤ sectionOrder (restrictOrder n j μ) 0
    simp only [occupiedOrders,Quad.LE] at hz
    clear * - hz
    omega
  apply numerical25 hl c.hi (a:=sectionOrder r 5) (b:=sectionOrder r 1)
    (c:=sectionOrder r 0) (e:=sectionOrder r 2) ho hmin
  all_goals
    clear * - ht h0 h1 h1b h2 h3 h4 h5 h6 h7 b0 b1 hlt counts
    omega

theorem no_root_at_17 (ht : strongCount n j = 25) (hc : (freeSet n j).card ≤ 17) : ¬ Root20 n j := by
  rintro ⟨G,hg,hd,hb,hz⟩
  obtain ⟨F,μ,c,_⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg hd
    (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide : 3825 ≤ 3840))) hz
  exact Nat.not_lt_of_ge hc (equation_free25 hij hj hbad hr ht c)

end Erdos699.Peaks.Eight.Quint.Geo.High
