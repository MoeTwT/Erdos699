module

public import Erdos699.EightGeoSignedExclusions
public import Erdos699.EightHighConclusion

/-!
# A degree-fifteen nonvanishing theorem for placement 5102

No bound on the number of strong marks is needed. The smallest
degree-fourteen pattern has just three units of slack in the
degree-87 intersection inequality, forcing all four equalities.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial ShortSpan Nine
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem sixteen {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    16 ≤ F.totalDegree := by
  have hlo := fourteen hij hj hbad hr c
  by_contra! h
  have ha := limits5102 c hij hj hbad hr
  have ho := ha.orders hlo c.hi
  have hw := ha.cut₁
  have hm := restricted c
  have hs := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  have hn := large hij hj hbad
  have hd : F.totalDegree = 14 ∨ F.totalDegree = 15 := by omega
  rcases hd with hd|hd
  · rw [hd] at hs ho hw
    simp only [HighOrders,Quad.LE,occupiedOrders] at ho hw
    rcases ho with ⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩
    · exact no_fourteen_3445 hij hj hn c.prime hd c.root hm hs
        (by omega) (by omega) (by omega) (by omega)
    · exact no_fourteen_4444 hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
    · exact no_fourteen_5362 hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
  · rw [hd] at hs ho
    simp only [HighOrders,Quad.LE,occupiedOrders] at ho
    rcases ho with ⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩
    · exact no_fifteen_3545 hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
    · exact no_fifteen_4544 hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
    · exact no_fifteen_5363 hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5

theorem degree_fifteen {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 15)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,μ,c,hF⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg
    (hd.trans (by decide)) hb hz
  exact Nat.not_lt_of_ge (sixteen hij hj hbad hr c) (Nat.lt_succ_of_le (hF.trans hd))

end Erdos699.Peaks.Eight.Quint.Geo.High
