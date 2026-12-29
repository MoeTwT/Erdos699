module

public import Erdos699.EightHighSection
public import Erdos699.EightHighHeight
import all Erdos699.EightFiveSection

/-! # The four free rows in the twenty-four mark argument -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial ShortSpan

set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 1000000000

private theorem gap {d : ℕ} (lo : 9 ≤ d) (hi : d ≤ 20) :
    (4100+25)*(8*(495*(495+1)/2)) + 24000000*(495*(d-1)) <
      24000000*((488+1)*(488+2)/2 - (488-d+1)*(488-d+2)/2) := by
  exact (by decide +kernel : ∀ a ∈ range 21, 9 ≤ a →
    (4100+25)*(8*(495*(495+1)/2)) + 24000000*(495*(a-1)) <
      24000000*((488+1)*(488+2)/2 - (488-a+1)*(488-a+2)/2)) d
      (mem_range.mpr (by omega)) lo

variable {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

theorem free_rows {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    FullRows (sectionOrder (restrictOrder n j μ)) F.totalDegree := by
  intro t ht
  have ht' : t < 8 := by simp at ht; omega
  refine (section_le c t).eq_of_not_lt ?_
  intro h
  have hc := (rowPoints_le hij hj hbad ht').trans ht'
  have hl : 1 ≤ (rowPoints n j t).card := by
    rw [rowPoints_card]
    exact Solo.strong_one hij hj hbad hr ht'
  have he := section_product c hij hj hbad hr (K:=495) (b:=488) (e:=986020) ht'
    (by decide) (by decide) (c.hi.trans (by decide)) (by decide) (by decide)
    (by
      apply lt_of_le_of_lt _ (gap c.lo c.hi)
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
    (by decide)
  exact he.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n) (by omega :
    986020 ≤ 984023 + 1997*(rowPoints n j t).card)).trans
      (rowPoints_weight hij hj hbad hr ht).le)

theorem of_root {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 20)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) (hz : eval ![(n:ℤ),(j:ℤ)] G = 0) :
    ∃ F μ, Equation n j 4100 F μ ∧ F.totalDegree ≤ G.totalDegree := by
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  have hd' := (totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd
  have ht := factor_height20 hg hd hb hdiv
  have lo : 9 ≤ F.totalDegree := by
    by_contra! hs
    have hx : covers n j F := by
      apply covers_of_root hij hj hbad hz'
      intro t hst s ht'
      have hp (i : Fin 2) : (![(t:ℤ),(s:ℤ)] i).natAbs ≤ 20 := by
        rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp <;> omega
      exact (factor_eval_le hg hdiv _ (shift_height20 hd hb _ hp)).trans
        (Nat.pow_le_pow_right (by decide) (by decide))
    have hl : 6 ≤ F.totalDegree := by
      by_contra! h
      exact hf.ne_zero (Balance.quintic_zero hij hj hbad hr (Nat.le_of_lt_succ h) hx)
    choose μ hu hv using fun p : GridPt => local_order hf.ne_zero (center p)
    apply Balance.low_exclusion hij hj hbad hr Wide.Sweep.checked7 Wide.Sweep.checked8
      (F:=F) (μ:=μ) _ (Nat.le_of_lt_succ hs)
    refine ⟨hf,hl,by omega,ht,hz',fun p _ => hu p,fun p _ => hv p,?_⟩
    intro p hp
    exact positive_order (hx p.1 (mem_points.mp hp).1 p.2 (mem_points.mp hp).2) (hu p)
  obtain ⟨μ,c⟩ := equation_of_prime hf lo hd' (by decide : 3000 ≤ 4100) (by decide) ht hz'
  exact ⟨F,μ,c,totalDegree_le_of_dvd_of_isDomain hdiv hg⟩

end Erdos699.Peaks.Eight.Quint.Geo.High
