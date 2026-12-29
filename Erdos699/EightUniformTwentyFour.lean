module

public import Erdos699.EightHigherProfiles
public import Erdos699.EightUniformTwentyThree
public import Erdos699.EightQuick24R7777
public import Erdos699.EightQuick24R6868
public import Erdos699.EightQuick24R7867
public import Erdos699.EightQuick24R7949

/-! # Nonvanishing through degree 24 in placement 5102 -/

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

theorem no_prime_twentyfour {F : Biv} (hf : Prime F) (hi : F.totalDegree ≤ 24)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : False := by
  by_cases hprev : F.totalDegree ≤ 23
  · exact no_prime_twentythree hij hj hbad hr hf hprev hb hz
  obtain ⟨m,hm,hs⟩ := profile24 hij hj hbad hr hf hb hz (by omega)
  rcases hm with e|e|e|e <;> rw [e] at hs
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full24.complete7777 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full24.complete6868 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full24.complete7867 ho hc hv hq
  · obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full24.complete7949 ho hc hv hq

theorem degree_twentyfour {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 24)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3848) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  exact no_prime_twentyfour hij hj hbad hr hf ((totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd)
    (factor_height32_bits hg (hd.trans (by decide)) hb hdiv) hz'

theorem cap_twentyfour {k : ℕ} (hk : 24 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ beyondBudget 25 k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  obtain ⟨A,ha,da,ba,hz⟩ := beyond_score hij hj hbad (Or.inr (Or.inl hr)) (D:=25)
    (by decide) (by decide) hk hu m hc h
  exact no_prime_twentyfour hij hj hbad hr ha (Nat.le_of_lt_succ da) ba hz

end Erdos699.Peaks.Eight.Quint.Geo.High
