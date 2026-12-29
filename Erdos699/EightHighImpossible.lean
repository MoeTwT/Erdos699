module

public import Erdos699.EightHighAssemble
public import Erdos699.EightHighDegree14
public import Erdos699.EightHighDegree15
public import Erdos699.EightHighDegree16
public import Erdos699.EightHighDegree17
public import Erdos699.EightHighDegree18
public import Erdos699.EightHighDegree19
public import Erdos699.EightHighDegree20

/-! # Exclusion of degrees fourteen through twenty for twenty-four marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Finset Nine
set_option Elab.async false
set_option maxHeartbeats 1200000

open High

theorem high_impossible {F : Biv} {μ : GridPt → ℕ} {P : Finset GridPt}
    (hf : Prime F) (hlo : 14 ≤ F.totalDegree)
    (hp : P.card = 24) (hs : ∀ p ∈ P, p.1 < 8 ∧ p.2 ≤ p.1)
    (hz : ∀ p, p ∉ P → μ p = 0)
    (hm : ∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hfree : FullRows (sectionOrder μ) F.totalDegree)
    (hocc : HighOrders F.totalDegree
      ⟨sectionOrder μ 5,sectionOrder μ 1,sectionOrder μ 0,sectionOrder μ 2⟩) : False :=
  conclude (collect degree14 degree15 degree16 degree17 degree18 degree19 degree20)
    hf hlo hp hs hz hm hfree hocc

end Erdos699.Peaks.Eight.Quint.Geo
