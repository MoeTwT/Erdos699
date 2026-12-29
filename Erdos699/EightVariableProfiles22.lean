module

public import Erdos699.EightVariablePrice22
public import Erdos699.EightExtendedCases

/-! # Seven possible vectors of full row orders in degree twenty-two -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
open Finset MvPolynomial Slots Nine Solo ShortSpan Residual Quartic025 Conic025 ExtendedContact
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2000000000


def Seven (m : Quad) : Prop :=
  m = ⟨5,7,6,7⟩ ∨
  m = ⟨6,7,5,7⟩ ∨
  m = ⟨6,7,5,8⟩ ∨
  m = ⟨6,7,6,6⟩ ∨
  m = ⟨7,7,5,7⟩ ∨
  m = ⟨7,7,6,6⟩ ∨
  m = ⟨8,7,5,7⟩

theorem seven {m : Quad} (ho : Extended.Orders 22 m) (h : Restrictions m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*22)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*22) : Seven m := by
  obtain ⟨a,b,c,d⟩ := m
  simp only [Extended.Orders, Quad.LE, Restrictions, Seven, Quad.mk.injEq] at *
  obtain ⟨ha,hb,hc,hd⟩ := h
  rcases ho with h'|h'|h'|h'|h'|h'
  · refine Or.inl ?_
    omega
  · by_cases h8 : d = 8
    · refine Or.inr (Or.inr (Or.inl ?_))
      omega
    by_cases h6 : a = 6
    · refine Or.inr (Or.inl ?_)
      omega
    by_cases h7 : a = 7
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      omega
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    omega
  · by_cases h6 : a = 6
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      omega
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    omega
  · have h4 : c ≤ 4 := by omega
    have h7 := lt_of_not_ge (fun x => ha x h4)
    exact (hc h4 (by omega)).elim
  · exact (hb (by omega) (by omega)).elim
  · exact (hd (by omega) (by omega)).elim

theorem profile22 {n j : ℕ} {F : Biv} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : Prime F) (hd : F.totalDegree = 22)
    (hb : ∀ e, (F.coeff e).natAbs ≤ 2^4000) (hz : eval ![(n:ℤ),(j:ℤ)] F = 0) :
    ∃ μ : GridPt → ℕ,
      (∀ p, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) ∧
      FullRows (sectionOrder μ) 22 ∧ Seven (occupiedOrders μ) := by
  obtain ⟨μ,c⟩ := Extended.equation_of_prime hf (by omega) (by omega)
    (by decide : 3000 ≤ 4100) le_rfl hb hz
  have hv := raw_data hij hj hbad hr c
  have hs := raw_full hij hj hbad hr c (by omega)
  obtain ⟨h1,h2⟩ := raw_cuts hij hj hbad hr c (by omega)
  have ho := Extended.orders hij hj hbad hr (by omega) c.hi hv h1 h2
  rw [hd] at ho h1 h2 hs
  exact ⟨μ,c.lower,hs,seven ho (restrictions hij hj hbad hr c hd) h1 h2⟩

end Erdos699.Peaks.Eight.Quint.Geo.High.Coupled
