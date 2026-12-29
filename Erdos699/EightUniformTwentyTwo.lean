module

public import Erdos699.EightSingleProfile22
public import Erdos699.EightLastPair22
public import Erdos699.EightBeyondScore

/-! # Nonvanishing through degree twenty-two in placement 5102 -/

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

theorem no_prime_twentytwo {F : Biv} (hf : Prime F) (hi : F.totalDegree ≤ 22)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : False := by
  by_cases h21 : F.totalDegree ≤ 21
  · exact no_prime_twentyone hij hj hbad hr hf h21 hb hz
  have hd : F.totalDegree = 22 := by omega
  obtain ⟨μ,c⟩ := Extended.equation_of_prime hf (by omega) (by omega)
    (by decide : 3000 ≤ 4100) le_rfl hb hz
  have hx := raw_data hij hj hbad hr c
  have hs := raw_full hij hj hbad hr c (by omega)
  obtain ⟨h1,h2⟩ := raw_cuts hij hj hbad hr c (by omega)
  have he := Extended.orders hij hj hbad hr (by omega) c.hi hx h1 h2
  rw [hd] at he h1 h2 hs
  have ha := seven he (restrictions hij hj hbad hr c hd) h1 h2
  have hm := c.lower
  have h0 : 3 ≤ sectionOrder μ 0 := by
    have ht : 3 ≤ (occupiedOrders μ).c := by
      rcases ha with h|h|h|h|h|h|h <;> rw [h] <;> decide
    exact ht
  obtain ⟨ν,u,v,ho,hc,hv,_⟩ := Coupled.oriented hij hj (large hij hj hbad) hf hd hz hm hs h0
  have hx' : profile 22 μ = ⟨22,(occupiedOrders μ).a,(occupiedOrders μ).b,
      (occupiedOrders μ).c,(occupiedOrders μ).d⟩ := rfl
  rw [hx'] at hc
  rcases ha with e|e|e|e|e|e|e <;> rw [e] at hc
  · exact (Full22.complete5767 ho hc).elim
  · exact final_pair hij hj hbad hr c hd (by rw [e]) (by rw [e])
  · exact (Full22.complete6758 ho hc).elim
  · exact (Full22.complete6766 ho hc hv).elim
  · exact (Full22.complete7757 ho hc hv).elim
  · exact (Full22.complete7766 ho hc).elim
  · exact (Full22.complete8757 ho hc).elim

theorem degree_twentytwo {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 22)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3848) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  exact no_prime_twentytwo hij hj hbad hr hf ((totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd)
    (factor_height32_bits hg (hd.trans (by decide)) hb hdiv) hz'

theorem cap_twentytwo {k : ℕ} (hk : 24 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ)
    (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ beyondBudget 23 k) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+136 := by
  by_contra! h
  obtain ⟨A,ha,da,ba,hz⟩ := beyond_score hij hj hbad (Or.inr (Or.inl hr)) (D:=23)
    (by decide) (by decide) hk hu m hc h
  exact no_prime_twentytwo hij hj hbad hr ha (Nat.le_of_lt_succ da) ba hz

theorem cap_twentytwo_linear {k : ℕ} (hk : 26 ≤ k) (hu : k ≤ 32)
    (m : GridPt → ℕ) (hc : (∑ p ∈ points n j, m p * (m p + 1) / 2) ≤ 23*k-231) :
    (∑ p ∈ points n j, m p * TwentyThree.score n j p) ≤ 1000000*k+136 := by
  have ht : 23*k-231 ≤ beyondBudget 23 k :=
    (by decide +kernel : ∀ q ∈ range 33, 26 ≤ q → 23*q-231 ≤ beyondBudget 23 q)
      k (mem_range.mpr (by omega)) hk
  exact cap_twentytwo hij hj hbad hr (by omega) hu m (hc.trans ht)

end Erdos699.Peaks.Eight.Quint.Geo.High
