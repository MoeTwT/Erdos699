module

public import Erdos699.EightSweepData
public import Erdos699.EightSweepSection

/-! # From an arbitrary small prime equation to an oriented section test -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide.Sweep
open MvPolynomial ShortSpan
open Solo (strongMarks strong_two fourteen_free)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n j : ℕ} {F : Biv} {μ : GridPt → ℕ}

theorem exclude (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (c : Balance.PrimeCurve n j F μ)
    (hd : F.totalDegree ≤ 8) (hc : verified F.totalDegree) : False := by
  have c' : Multi.Curve n j F μ := ⟨c.prime,c.lo,hd.trans (by decide),c.height,c.root,
    c.upper,c.lower,c.pos,by omega⟩
  obtain ⟨w,hw⟩ := data_exists hij hj hbad hr c'
  have h2 := (by decide : 2 ≤ 6).trans c.lo
  apply reject (w:=w) _ hc
  refine ⟨hw.shape,hw.occupied,hw.pos,hw.seven,hw.eight,?_,?_,
    Grid.free_moments c.prime rfl h2 hw.jets hw.full,law c.prime rfl h2 hw.jets,
    Grid.passes_true c.prime rfl h2 hw.jets hw.full⟩
  · intro t ht
    refine ⟨hw.full t ht,hw.shape t (by simp at ht; omega),?_,by omega⟩
    rw [hw.exactCount _ ht]
    exact strong_two hij hj hbad hr (by simpa using ht)
  have h3 : w.r3.count = _ := hw.exactCount 3 (by decide)
  have h4 : w.r4.count = _ := hw.exactCount 4 (by decide)
  have h6 : w.r6.count = _ := hw.exactCount 6 (by decide)
  have h7 : w.r7.count = _ := hw.exactCount 7 (by decide)
  rw [h3,h4,h6,h7]
  simpa [Finset.sum_insert,add_assoc] using fourteen_free hij hj hbad hr

end Erdos699.Peaks.Eight.Quint.Wide.Sweep
