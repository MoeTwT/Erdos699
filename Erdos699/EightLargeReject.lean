module

public import Erdos699.EightLargeSection
public import Erdos699.EightLargeClassify
public import Erdos699.EightExactEighteen
public import Erdos699.EightGeoSignedWide1920
public import Erdos699.EightThirteenPeaks

/-!
# Eliminating the last three degrees at the larger row height

The exact pattern in degree eighteen requires incompatible levels for
three and five. Degrees nineteen and twenty reduce to seven patterns.
All of the tests here allow the full triangular grid.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset MvPolynomial ShortSpan Nine Solo
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem no_equal18 {m : Quad} (h : LargeData 18 (levels n) m) (hb : m.b ≤ 5)
    (hc : m.c ≤ 5) : False := by
  have b := h.cb.lower 5 710870 [(1998,571,285821),(1318,381,289128)] (by decide +kernel) hb
  have c := h.cc.lower 5 714177 [(1998,571,285821)] (by decide +kernel) hc
  have hu := (TwentyThree.peak_data hij hj hbad hr).b
  clear * - b c hu
  omega

theorem large_reject (hN : 2^1100000000 ≤ n) {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) : False := by
  have h := large_limits5102 c hij hj hbad hN hr
  have hn := large hij hj hbad
  have hs := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  have hm := restricted c
  have hd : F.totalDegree = 18 ∨ F.totalDegree = 19 ∨ F.totalDegree = 20 := by
    have hlo := eighteen hij hj hbad hr c
    have hhi := c.hi
    clear * - hlo hhi
    omega
  clear hN
  rcases hd with hd | hd | hd <;> rw [hd] at h hs
  · have he := exact18 hij hj hbad hr c hd
    simp [Priced.profile] at he
    apply no_equal18 hij hj hbad hr h
    · simp only [occupiedOrders]; omega
    · simp only [occupiedOrders]; omega
  · let make := fun m : Quad => (⟨19,m.a,m.b,m.c,m.d⟩ : CutGrid.Pattern)
    rcases classify19 hij hj hbad hr h with he|he|he|he
    · exact no_nineteen_5656_all hij hj hn c.prime hd c.root hm hs (congrArg make he)
    · exact no_nineteen_5746_all hij hj hn c.prime hd c.root hm hs (congrArg make he)
    · exact no_nineteen_6565_all hij hj hn c.prime hd c.root hm hs (congrArg make he)
    · exact no_nineteen_7483_all hij hj hn c.prime hd c.root hm hs (congrArg make he)
  · let make := fun m : Quad => (⟨20,m.a,m.b,m.c,m.d⟩ : CutGrid.Pattern)
    rcases classify20 hij hj hbad hr h with he|he|he
    · exact no_twenty_5756_all hij hj hn c.prime hd c.root hm hs (congrArg make he)
    · exact no_twenty_6747_all hij hj hn c.prime hd c.root hm hs (congrArg make he)
    · exact no_twenty_7484_all hij hj hn c.prime hd c.root hm hs (congrArg make he)

end Erdos699.Peaks.Eight.Quint.Geo.High
