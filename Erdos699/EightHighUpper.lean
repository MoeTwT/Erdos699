module

public import Erdos699.EightHighFree
public import Erdos699.EightTightSections
public import Erdos699.EightGeoSignedTwelve
import all Erdos699.EightFiveSection

/-!
# Large factors at a candidate of placement 5102

Sharper contact estimates through degree thirteen allow a factor height
of 2^4000. The full row, including every weak point, is used here.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open MvPolynomial ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem fourteen {F : Biv} {μ : GridPt → ℕ} (c : Equation n j 4100 F μ) :
    14 ≤ F.totalDegree := by
  by_contra! h
  have hd : F.totalDegree ≤ 13 := Nat.le_of_lt_succ h
  have c' : Geo.Equation n j 4100 F μ :=
    ⟨c.prime,c.lo,hd.trans (by decide),by decide,by decide,c.height,c.root,c.upper,c.lower⟩
  obtain ⟨df,ho⟩ := orders_through_thirteen c' hij hj hbad hr hd
  have hs := Geo.free_rows c' hij hj hbad (Or.inr (Or.inl hr))
  rw [df] at hs
  exact no_twelve hij hj (large hij hj hbad) c.prime df c.root c.lower hs
    (congrArg Nine.Quad.c ho) (congrArg Nine.Quad.b ho)
    (congrArg Nine.Quad.d ho) (congrArg Nine.Quad.a ho)

theorem degree_thirteen {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 13)
    (hb : ∀ e, (G.coeff e).natAbs ≤ 2^3840) : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := by
  intro hz
  obtain ⟨F,μ,c,hF⟩ := of_root hij hj hbad (Or.inr (Or.inl hr)) hg
    (hd.trans (by decide)) hb hz
  exact Nat.not_lt_of_ge (fourteen hij hj hbad hr c) (Nat.lt_succ_of_le (hF.trans hd))

end Erdos699.Peaks.Eight.Quint.Geo.High
