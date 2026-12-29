module

public import Erdos699.EightNeighbor35Second
public import Erdos699.EightHighConclusion
import all Erdos699.Eight025FullCaps

/-! # The joint bound at three and five leaves four patterns in degree seventeen. -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine Slots Solo ShortSpan MvPolynomial Residual Quartic025
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem Data.refine17 {x m : Quad} (h : Data 17 x m)
    (hp : x.b < 678472 ∨ x.c < 750000) :
    Quad.LE ⟨3,5,5,6⟩ m ∨ Quad.LE ⟨5,6,3,6⟩ m ∨
    Quad.LE ⟨5,6,4,5⟩ m ∨ Quad.LE ⟨6,3,7,3⟩ m := by
  have hb : m.b ≤ 5 → 688937 ≤ x.b :=
    h.cb.lower 5 688937 [(1160,355,306095),(820,255,311061)] (by decide +kernel)
  have hc : m.c ≤ 4 → 752737 ≤ x.c :=
    h.cc.lower 4 752737 [(1161,287,247261)] (by decide +kernel)
  have hx : 6 ≤ m.b ∨ 5 ≤ m.c := by omega
  have hs := h.degree17
  have hw := h.cut₁
  clear * - hx hs hw
  simp only [HighOrders,Quad.LE] at hs ⊢
  omega

theorem refined17 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hd : F.totalDegree = 17) :
    let m := occupiedOrders (restrictOrder n j μ)
    Quad.LE ⟨3,5,5,6⟩ m ∨ Quad.LE ⟨5,6,3,6⟩ m ∨
    Quad.LE ⟨5,6,4,5⟩ m ∨ Quad.LE ⟨6,3,7,3⟩ m := by
  have ht := slot_lt n
  have hv := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2),Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5),Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hv 2) (hv 3) (hv 5) (hv 7)
  have ha := limits5102 c hij hj hbad hr
  rw [hd] at ha
  exact ha.refine17 (Hk.Neighbors.larger_five
    (PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))) hin)

end Erdos699.Peaks.Eight.Quint.Geo.High
