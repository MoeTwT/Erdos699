module

public import Erdos699.EightLongRoot
public import Erdos699.EightGeoSignedTwelve
public import Erdos699.EightCenteredSystem
public import Erdos699.EightWeightedFifteen

/-!
# A degree-thirteen nonvanishing and product test for placement 5102

The two section certificates are shared with the other placements.
The final degree-twelve intersection test uses the first certificate.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset ShortSpan Wide

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h : residues n 3 = ⟨5,1,0,2⟩) (h7 : Sweep.verified 7) (h8 : Sweep.verified 8)
include hij hj hbad h h7 h8

theorem no_root13 {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 13)
    (hb : ∀ d, (G.coeff d).natAbs ≤ 2^2710) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,μ,c,df,hs,h0,h1,h2,h5⟩ := at_twelve hij hj hbad h h7 h8 hg hd hb hz
  exact no_twelve hij hj (large hij hj hbad) c.prime df c.root c.lower hs h0 h1 h2 h5

theorem product13 {S : Finset GridPt} {m : GridPt → ℕ}
    (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    (ht : (∑ p ∈ S, m p * (m p + 1) / 2) ≤ 104) :
    (∏ p ∈ S, Nat.gcd (n-p.1) (j-p.2) ^ m p)^1000000 ≤ n^13000017 := by
  by_contra! hw
  obtain ⟨G,hG,hd,hb,hz⟩ := Centered.exists_thirteen hg ht
  have hm : ∑ p ∈ S, m p ≤ 135 := by
    refine le_trans (b:=∑ p ∈ S, m p * (m p + 1) / 2) (sum_le_sum ?_) (by omega)
    intro p _
    rcases m p with _|w
    · decide
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl h))
  exact no_root13 hij hj hbad h h7 h8 hG hd
    (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide)))
    (weighted15_root hn hij.le (by clear * - hj; omega : j ≤ n) (by decide : 13 ≤ 15) hg hm hw hd
      (fun e => (hb e).trans (Nat.pow_le_pow_right (by decide) (by decide))) hz)

end Erdos699.Peaks.Eight.Quint.Geo
