module

public import Erdos699.EightSoloCurveLine
import all Erdos699.EightLineCoverSmall

/-!
# Quantitative cost of omitting all but thirteen marks

A quartic without a Y⁴ term through any thirteen grid points cannot
vanish at the candidate once a row contains four large marks. This
bounds the product of all prime powers on the prescribed set.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset Slots ShortSpan PairMass LineCover

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 1500000

variable {n j : ℕ} {S : Finset (ℕ × ℕ)}

theorem thirteen_mass (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (hex : ∃ t : ℕ, t < 8 ∧ 4 ≤ (largeMarks n j t).card) (hs : S.card ≤ 13) :
    (∏ p ∈ (primes n).filter (fun p => (n%p,j%p) ∈ S), top n 8 p) ≤ 2^145*n^4 := by
  let A := S.filter fun x => x.1 < 8 ∧ x.2 < 8
  have ha : A.card ≤ 13 := (card_filter_le _ _).trans hs
  obtain ⟨P,hk,hne,hz,hb,hl⟩ := Box.thirteen_vertical ha (fun _ hp => (mem_filter.mp hp).2)
  obtain ⟨t,ht,h4⟩ := hex
  have hp : P.val n j ≠ 0 := by
    intro h
    exact (Nat.not_succ_le_self 3) (h4.trans (P.three_large hij hj hbad hr ht hne hk hl h))
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr hp) ?_).trans (hb n j (by omega) (by omega))
  apply LineCover.charge (n:=n) (filter_subset _ _)
  intro p hpr
  obtain ⟨hm,hs'⟩ := mem_filter.mp hpr
  obtain ⟨hu,hv,hn,hy,_⟩ := point hij hj hbad hm
  have h0 : P.val (n%p : ℕ) (j%p : ℕ) = 0 :=
    hz (n%p,j%p) (mem_filter.mpr ⟨hs',hu,by dsimp; omega⟩)
  have hd := P.grid_dvd (by omega : n%p ≤ n) (by omega : j%p ≤ j)
  rw [h0,sub_zero] at hd
  exact (Nat.dvd_gcd hn hy).trans (Int.natAbs_dvd_natAbs.mpr hd)

end Erdos699.Peaks.Eight.Quartic025
