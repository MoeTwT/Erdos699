module

public import Erdos699.EightExtendedD21
public import Erdos699.EightExtendedD22
public import Erdos699.EightExtendedD23
public import Erdos699.EightExtendedD24
public import Erdos699.EightExtendedD25
public import Erdos699.EightExtendedD26
public import Erdos699.EightExtendedD27
public import Erdos699.EightNext25Finish
public import Erdos699.EightNeighbor35
public import Erdos699.EightNeighbor57Third
public import Erdos699.EightNeighbor57Fourth
import Mathlib.Tactic.ClearExcept

/-! # Combining the section bounds with joint estimates for three pairs of primes -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High.Extended
open Nine Slots Residual Hk.Neighbors
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000

private theorem last_pair {n : ℕ} {w : Quad} (hin : JointSlots.Input n w) :
    (levels n).a < 784201 ∨ (levels n).d < 675701 := by
  have h := (Hk.Next25.Rounded.remainingPrices hin).h27_3
  by_contra! hh
  exact (not_lt_of_ge (h.trans
    (Hk.pairPrice_anti (by decide) hh.1 (Nat.zero_le _) hh.2))) (by decide +kernel)

theorem orders {n j d : ℕ} {m : Quad} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hlo : 21 ≤ d) (hhi : d ≤ 27)
    (h : Data d (levels n) m)
    (h₁ : 33*m.a + 77*m.b + 91*m.c + 58*m.d ≤ 76*d)
    (h₂ : 55*m.a + 116*m.b + 110*m.c + 101*m.d ≤ 116*d) : Orders d m := by
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := PeakBoundary.triple_large hij hj hbad (Or.inr (Or.inl hr))
  have hd' : d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 ∨ d = 27 := by
    clear * - hlo hhi
    omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.degree21 h₁ h₂
  · exact h.degree22 h₁ h₂
  · exact h.degree23 h₁ h₂ (Or.symm (fourth_corner57 hn hin (by decide +kernel)))
  · exact h.degree24 h₁ h₂ (Or.symm (third_corner57 hn hin (by decide +kernel)))
      (corner35 hn hin (by decide +kernel))
  · exact h.degree25 h₁ h₂
  · exact h.degree26 h₁ h₂ (last_pair hin)
  · exact h.degree27 h₁ h₂

end Erdos699.Peaks.Eight.Quint.Geo.High.Extended
