module

public import Erdos699.EightHigherProfiles
public import Erdos699.EightTogether25
public import Erdos699.EightTogether7958
public import Erdos699.EightUniformTwentyFour
public import Erdos699.EightQuick25R6869
public import Erdos699.EightQuick25R7868
public import Erdos699.EightQuick25R8868
public import Erdos699.EightQuick25R7877
public import Erdos699.EightQuick25R8958

/-! # Nonvanishing through degree 25 in placement 5102 -/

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

theorem no_prime_twentyfive {F : Biv} (hf : Prime F) (hi : F.totalDegree ≤ 25)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : False := by
  by_cases hprev : F.totalDegree ≤ 24
  · exact no_prime_twentyfour hij hj hbad hr hf hprev hb hz
  have hd : F.totalDegree = 25 := by omega
  obtain ⟨μ,c,he,⟨h1,h2⟩,hs⟩ :=
    candidate hij hj hbad hr hf hd (by decide) (by decide) hb hz
  have hv := vectors25 he (cuts25 hij hj hbad hr c hd) h1 h2
  have hg : 3 ≤ (occupiedOrders μ).c := by
    rcases hv with e|e|e|e|e|e|e|e <;> rw [e] <;> decide
  replace hs := hs hg
  rcases hv with e|e|e|e|e|e|e|e
  · exact (pair25 hij hj hbad hr c hd (by simp [e]) (by simp [e]))
  · exact no6868 hij hj hbad hr c hd e
  · rw [e] at hs
    obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full25.complete6869 ho hc hv hq
  · rw [e] at hs
    obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full25.complete7868 ho hc hv hq
  · rw [e] at hs
    obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full25.complete8868 ho hc hv hq
  · rw [e] at hs
    obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full25.complete7877 ho hc hv hq
  · exact no7958 hij hj hbad hr c hd e
  · rw [e] at hs
    obtain ⟨ν,u,v,ho,hc,hv,hq⟩ := hs
    exact Full25.complete8958 ho hc hv hq

theorem degree_twentyfive {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 25)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3848) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  exact no_prime_twentyfive hij hj hbad hr hf ((totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd)
    (factor_height32_bits hg (hd.trans (by decide)) hb hdiv) hz'

theorem cap_twentyfive {k : ℕ} (hk : 24 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ beyondBudget 26 k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  obtain ⟨A,ha,da,ba,hz⟩ := beyond_score hij hj hbad (Or.inr (Or.inl hr)) (D:=26)
    (by decide) (by decide) hk hu m hc h
  exact no_prime_twentyfive hij hj hbad hr ha (Nat.le_of_lt_succ da) ba hz

end Erdos699.Peaks.Eight.Quint.Geo.High
