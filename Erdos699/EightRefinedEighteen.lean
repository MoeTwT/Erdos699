module

public import Erdos699.EightHighSeventeen
public import Erdos699.EightHighSupport
public import Erdos699.EightGenusHighOrigin

/-! # At most twenty-five marks leave three lower patterns in degree eighteen. -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Nine Slots Solo ShortSpan MvPolynomial Finset
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

theorem Data.refine18 {x m : Quad} (h : Data 18 x m) (hl : m.c ≤ 7) :
    Quad.LE ⟨4,5,5,6⟩ m ∨ Quad.LE ⟨5,5,5,5⟩ m ∨ Quad.LE ⟨5,6,4,6⟩ m := by
  have hc : m.c ≤ 3 → 821289 ≤ x.c :=
    h.cc.lower 3 821289 [(1293,231,178709)] (by decide +kernel)
  have hd : m.d ≤ 6 → 645820 ≤ x.d :=
    h.cd.lower 6 645820 [(1280,442,345368),(905,317,350354),(723,256,354178)] (by decide +kernel)
  have hx : 4 ≤ m.c ∨ 7 ≤ m.d := by
    by_contra! hh
    exact h.exclude 670 ⟨0,0,821289,645820⟩ (by decide +kernel)
      ⟨Nat.zero_le _,Nat.zero_le _,hc (by omega),hd (by omega)⟩
  have hs := h.degree18
  have hw := h.cut₁
  clear * - hx hs hw hl
  simp only [HighOrders,Quad.LE] at hs ⊢
  omega

theorem support_size {n j : ℕ} {μ : GridPt → ℕ} (hc : strongCount n j ≤ 25) :
    (triangleGrid.filter (fun p => 0 < restrictOrder n j μ p)).card ≤ 25 := by
  have hh : triangleGrid.filter (fun p => 0 < restrictOrder n j μ p) ⊆ points n j := by
    intro p hp
    by_contra hh
    have h := (mem_filter.mp hp).2
    simp [restrictOrder,hh] at h
  exact (card_le_card hh).trans ((points_card n j).le.trans hc)

theorem refined18 {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}
    (c : Equation n j 4100 F μ) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hd : F.totalDegree = 18) (hc : strongCount n j ≤ 25) :
    let m := occupiedOrders (restrictOrder n j μ)
    Quad.LE ⟨4,5,5,6⟩ m ∨ Quad.LE ⟨5,5,5,5⟩ m ∨ Quad.LE ⟨5,6,4,6⟩ m := by
  have ha := limits5102 c hij hj hbad hr
  have hf := free_rows hij hj hbad (Or.inr (Or.inl hr)) c
  have ho := origin_at_25 (P:=points n j) (n:=n) (j:=j) (by omega) c.prime
    (by omega) c.hi c.root ((points_card n j).le.trans hc)
    (fun p => (support_exact c hij hj hbad p).mp) (restricted c) hf (ha.orders (by omega) c.hi)
  rw [hd] at ha
  exact ha.refine18 ho

end Erdos699.Peaks.Eight.Quint.Geo.High
