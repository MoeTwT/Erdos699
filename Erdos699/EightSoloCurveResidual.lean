module

public import Erdos699.EightSoloCurveMass
import all Erdos699.EightSoloCurveLine
import all Erdos699.EightLineCoverSmall
import all Erdos699.EightGridSupport

/-!
# Quantitative cost of omitting all but thirteen marks

A quartic without a Y⁴ term through any thirteen grid points cannot
vanish at the candidate once a row contains four large marks. This
bounds the product of all prime powers on the prescribed set. After
allowing one additional line the remaining powers still have positive
weight uniformly in the row number.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots ShortSpan PairMass LineCover

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

variable {n j : ℕ} {S : Finset (ℕ × ℕ)}

theorem outside_thirteen_and_line (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) (hs : S.card ≤ 13)
    {l : Line} (hl : valid l) :
    n^71908 < (∏ p ∈ (primes n).filter (fun p => (n%p,j%p) ∉ S ∧ ¬hit (n%p) (j%p) l),
      top n 8 p)^1000000 := by
  let M := ∏ p ∈ (primes n).filter (fun p => (n%p,j%p) ∉ S ∧ ¬hit (n%p) (j%p) l), top n 8 p
  have hM : 0 < M := prod_pos fun _ hp => pow_pos (PairMass.mem (mem_filter.mp hp).1).1.pos _
  have hline := value_bounds hij hj hbad hl
  let B := (primes n).filter (fun p => (n%p,j%p) ∈ S)
  have hp : 0 < ∏ p ∈ B, top n 8 p :=
    prod_pos fun _ hb => pow_pos (PairMass.mem (mem_filter.mp hb).1).1.pos _
  have hdiv : (∏ p ∈ primes n, top n 8 p) ∣ (∏ p ∈ B, top n 8 p) * (value n j l * M) := by
    apply LineCover.charge (Subset.refl _)
    intro p hpr
    by_cases he : (n%p,j%p) ∈ S
    · exact dvd_mul_of_dvd_left (dvd_prod_of_mem (top n 8) (mem_filter.mpr ⟨hpr,he⟩)) _
    apply dvd_mul_of_dvd_right
    by_cases hh : hit (n%p) (j%p) l
    · obtain ⟨hu,hv,hn,hy,_⟩ := point hij hj hbad hpr
      exact dvd_mul_of_dvd_left ((Nat.dvd_gcd hn hy).trans (gcd_line (by omega) (by omega) hh)) _
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (top n 8) (mem_filter.mpr ⟨hpr,he,hh⟩)) _
  by_contra! h
  have hbudget : (M*2^145)^1000000 ≤ n^71910 := by
    have hc := GridSupport.scale_bound (by decide : 0 < 2) (le_refl ((2:ℕ)^145))
      (large hij hj hbad) (by decide : 145*1000000 ≤ 100000000*2)
    rw [mul_pow,show 71910 = 71908+2 by decide,pow_add]
    exact Nat.mul_le_mul h hc
  apply (LineCover.high_with hij hj hbad hbudget).not_ge
  refine (Nat.le_of_dvd (Nat.mul_pos hp (Nat.mul_pos hline.1 hM)) hdiv).trans ?_
  apply (Nat.mul_le_mul (thirteen_mass hij hj hbad hr hex hs)
    (Nat.mul_le_mul_right M hline.2)).trans
  calc
    _ = M*2^145*(16*n*n^4) := by ring
    _ ≤ _ := by
      rw [pow_succ' (16*n) 4]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (by decide)) _))

end Erdos699.Peaks.Eight.Quartic025
