module

public import Erdos699.EightHighSixteen
public import Erdos699.EightGenusSeventeenUniform
public import Erdos699.EightRefinedSeventeen
public import Erdos699.EightHighSeventeen

/-! # The seventeenth degree is impossible regardless of the number of marks. -/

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

theorem eighteen {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    18 ≤ F.totalDegree := by
  have hlo := seventeen hij hj hbad hr c
  by_contra! h
  have hd : F.totalDegree = 17 := by omega
  have ho := refined17 c hij hj hbad hr hd
  have hs := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  rw [hd] at hs
  have hm := restricted c
  have hn := large hij hj hbad
  simp only [Quad.LE,occupiedOrders] at ho
  rcases ho with ⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩|⟨h5,h1,h0,h2⟩
  · exact no_seventeen_3556_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
  · exact no_seventeen_5636_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
  · exact no_seventeen_5645_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5
  · exact no_seventeen_6373_all hij hj hn c.prime hd c.root hm hs h0 h1 h2 h5

theorem degree_seventeen {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 17)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,μ,c,hF⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg
    (hd.trans (by decide)) hb hz
  exact Nat.not_lt_of_ge (eighteen hij hj hbad hr c) (Nat.lt_succ_of_le (hF.trans hd))

end Erdos699.Peaks.Eight.Quint.Geo.High
