module

public import Erdos699.EightHighSixteen
public import Erdos699.EightGeoSignedAll16

/-! # The sixteenth degree is impossible regardless of the number of marks. -/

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

theorem seventeen {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    17 ≤ F.totalDegree := by
  have hlo := sixteen hij hj hbad hr c
  by_contra! h
  have hd : F.totalDegree = 16 := by omega
  have ho := (limits5102 c hij hj hbad hr).orders ((by decide : 14 ≤ 16).trans hlo) c.hi
  have hs := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  rw [hd] at ho hs
  exact no_sixteen hij hj (large hij hj hbad) c.prime hd c.root (restricted c) hs ho

theorem degree_sixteen {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 16)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,μ,c,hF⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg
    (hd.trans (by decide)) hb hz
  exact Nat.not_lt_of_ge (seventeen hij hj hbad hr c) (Nat.lt_succ_of_le (hF.trans hd))

end Erdos699.Peaks.Eight.Quint.Geo.High
