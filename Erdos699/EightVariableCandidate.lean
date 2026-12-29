module

public import Erdos699.EightSingleProfile22
public import Erdos699.EightUniformTwentyTwo
public import Erdos699.EightResidualSphere

/-! # Reducing higher degree prime curves to possible row orders -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact Priced
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000


theorem oriented_large {d : ℕ} (hd3 : 3 ≤ d) {μ : GridPt → ℕ} {F : Biv} {n j : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2) (hn : 2^100000000 ≤ n)
    (hf : Prime F) (hd : F.totalDegree = d) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (hs : FullRows (sectionOrder μ) d) (h0 : 3 ≤ sectionOrder μ 0) :
    ∃ (ν : GridPt → ℕ) (u v : Loss), u.code ≤ v.code ∧
      Conditions 36 ν (profile d μ) u v ∧ Full18.Possible d ν ∧
      ResidualCheck.Necessary d ν := by
  have hN : (triangleGrid.filter (fun p => 0 < μ p)).card ≤ 36 :=
    (card_filter_le _ _).trans (show triangleGrid.card ≤ 36 by decide +kernel)
  have hc := conditions hij hj hn hf hd hd3 hz hm hs hN h0
  have hp := Full18.possible_flip hf hd hd3 hm (hs 3 (by decide))
  have hr := ResidualCheck.necessary_flip hf hd hd3 hm
  rcases le_total (Priced.loss d μ false).code (Priced.loss d μ true).code with h|h
  · exact ⟨_,_,_,h,hc false,hp false,hr false⟩
  · exact ⟨_,_,_,h,hc true,hp true,hr true⟩

def Survives (d : ℕ) (m : Quad) : Prop :=
  ∃ (ν : GridPt → ℕ) (u v : Loss), u.code ≤ v.code ∧
    Conditions 36 ν ⟨d,m.a,m.b,m.c,m.d⟩ u v ∧ Full18.Possible d ν ∧
    ResidualCheck.Necessary d ν

theorem candidate {n j d : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : Prime F) (hd : F.totalDegree = d)
    (hl : 23 ≤ d) (hu : d ≤ 27)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    ∃ μ : GridPt → ℕ, Extended.Equation n j 4100 F μ ∧ Extended.Orders d (occupiedOrders μ) ∧
      (let m := occupiedOrders μ
       33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*d ∧
       55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*d) ∧
      (3 ≤ (occupiedOrders μ).c → Survives d (occupiedOrders μ)) := by
  obtain ⟨μ,c⟩ := Extended.equation_of_prime hf (by omega) (by omega)
    (by decide : 3000 ≤ 4100) le_rfl hb hz
  have hx := raw_data hij hj hbad hr c
  have hs := raw_full hij hj hbad hr c (by omega)
  obtain ⟨h1,h2⟩ := raw_cuts hij hj hbad hr c (by omega)
  have he := Extended.orders hij hj hbad hr (by omega) c.hi hx h1 h2
  rw [hd] at he h1 h2 hs
  exact ⟨μ,c,he,⟨h1,h2⟩,fun h0 =>
    oriented_large (by omega) hij hj (large hij hj hbad) hf hd hz c.lower hs h0⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
