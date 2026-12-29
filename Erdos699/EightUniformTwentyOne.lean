module

public import Erdos699.EightExactProfile21
public import Erdos699.EightFactor27
public import Erdos699.EightCenteredFactor
public import Erdos699.EightGeoSignedWide21R5667
public import Erdos699.EightGeoSignedWide21R5757
public import Erdos699.EightGeoSignedWide21R6847
public import Erdos699.EightGeoSignedWide21R7494
public import Erdos699.EightGeoSignedWide21R7666
public import Erdos699.EightGeoSignedWide21R7756
public import Erdos699.EightGeoSignedWide21R8493
public import Erdos699.EightGeoSignedWide21R6666
public import Erdos699.EightGeoSignedWide21R6756

/-!
# Nonvanishing in degree 21 for placement 5102

The orders on the four occupied rows form one of nine vectors.
The exceptional vector (6,7,5,6) also uses the restrictions of the
prime equation to lines in the three grid directions.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial Nine ShortSpan Priced
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem no_prime_twentyone {F : Biv} (hf : Prime F) (hi : F.totalDegree ≤ 21)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000)
    (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) : False := by
  have hu := hi.trans (by decide : 21 ≤ 27)
  obtain ⟨lo,μ,hm,hs,_,h,h₁,h₂⟩ := Extended.sections hij hj hbad hr hf
    (factor27_low hij hj hbad hr hf hu hb hz) hu hb hz
  have he := Extended.orders hij hj hbad hr lo hu h h₁ h₂
  have hd := hi.antisymm lo
  rw [hd] at hs he h₁
  have ha := Extended.exact21 he h₁
  have h0 : 3 ≤ sectionOrder μ 0 := by
    simp only [Extended.Orders,Quad.LE,occupiedOrders] at he
    omega
  obtain ⟨ν,u,v,ho,hc,hv⟩ := Extended.oriented hij hj (large hij hj hbad) hf hd hz hm hs h0
  have hx : profile 21 μ = ⟨21,(occupiedOrders μ).a,(occupiedOrders μ).b,
      (occupiedOrders μ).c,(occupiedOrders μ).d⟩ := rfl
  rw [hx] at hc
  rcases ha with e|e|e|e|e|e|e|e|e
  · rw [e] at hc
    exact Full21.complete5667 ho hc
  · rw [e] at hc
    exact Full21.complete5757 ho hc
  · rw [e] at hc
    exact Full21.complete6847 ho hc
  · rw [e] at hc
    exact Full21.complete7494 ho hc
  · rw [e] at hc
    exact Full21.complete7666 ho hc
  · rw [e] at hc
    exact Full21.complete7756 ho hc
  · rw [e] at hc
    exact Full21.complete8493 ho hc
  · rw [e] at hc
    exact Full21.complete6666 ho hc
  · rw [e] at hc
    exact Full21.complete6756 ho hc hv

theorem degree_twentyone {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 21)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3848) :
    eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  exact no_prime_twentyone hij hj hbad hr hf ((totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd)
    (factor_height32_bits hg (hd.trans (by decide)) hb hdiv) hz'

end Erdos699.Peaks.Eight.Quint.Geo.High
