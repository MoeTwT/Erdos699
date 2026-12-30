module

public import Erdos699.EightHigherProfiles
public import Erdos699.EightUniformTwentyFive
public import Erdos699.EightQuick26R6879
public import Erdos699.EightQuick26R7878
public import Erdos699.EightQuick26R7968
public import Erdos699.EightQuick26R8968
public import Erdos699.EightQuick26R9787
public import Erdos699.EightQuick26R95115

/-! # Nonvanishing through degree 26 in placement 5102 -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial Nine Solo ShortSpan Priced Coupled
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem no_prime_twentysix {F : Biv} (hf : Prime F) (hi : F.totalDegree ≤ 26)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : False := by
  by_cases hprev : F.totalDegree ≤ 25
  · exact no_prime_twentyfive hij hj hbad hr hf hprev hb hz
  obtain ⟨m,hm,hs⟩ := profile26 hij hj hbad hr hf hb hz (by omega)
  rcases hm with e|e|e|e|e|e <;> rw [e] at hs
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full26.complete6879 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full26.complete7878 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full26.complete7968 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full26.complete8968 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full26.complete9787 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full26.complete95115 ho hc hv hq

theorem degree_twentysix {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 26)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3848) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  exact no_prime_twentysix hij hj hbad hr hf ((totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd)
    (factor_height32_bits hg (hd.trans (by decide)) hb hdiv) hz'

theorem cap_twentysix {k : ℕ} (hk : 24 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ beyondBudget 27 k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  obtain ⟨A,ha,da,ba,hz⟩ := beyond_score hij hj hbad (Or.inr (Or.inl hr)) (D:=27)
    (by decide) (by decide) hk hu m hc h
  exact no_prime_twentysix hij hj hbad hr ha (Nat.le_of_lt_succ da) ba hz

end Erdos699.Peaks.Eight.Quint.Geo.High
