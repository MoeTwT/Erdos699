module

public import Erdos699.EightGeoSignedClass16
public import Erdos699.EightGeoSignedCover4545
public import Erdos699.EightGeoSignedCover5545
public import Erdos699.EightGeoSignedCover4554
public import Erdos699.EightGeoSignedCover5373
public import Erdos699.EightGeoSignedCover5454
public import Erdos699.EightGeoSignedCover6454
public import Erdos699.EightGeoSignedCover5635

/-! # Exclusion of all the necessary degree sixteen patterns -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial Sixteen
set_option Elab.async false
set_option exponentiation.threshold 1000000

theorem no_sixteen {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = 16) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) 16)
    (ho : HighOrders 16 (occupiedOrders μ)) : False :=
  Sixteen.exclude hij hj hn hf hd hz hm hs ho complete4545 complete5545 complete4554
    complete5373 complete5454 complete6454 complete5635

end Erdos699.Peaks.Eight.Quint.Geo
