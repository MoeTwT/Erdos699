module

public import Erdos699.EightSix2061Lower74
public import Erdos699.EightSix2061Overlap
public import Erdos699.EightSix2061Price
public import Erdos699.EightSix2061Tree
public import Erdos699.EightResidualGap

/-!
# An alternative for a putative exceptional row of order 2061

The two polynomial estimates hold unconditionally on an exceptional row.
If all the additional ordinary estimates hold too, every choice of three
real parameters in the unit interval has strictly bounded total loss.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Six2061
open Nine Nine.Combine

theorem loss_lt_of_ordinary {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩)
    (ho : ProductTree.Valid ordinary (levels n)) {s t u : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    lossTwo (levels n).a s + lossThree (levels n).b t + lossSeven (levels n).d u <
      (337574:ℝ)/1000000 := by
  have hx : (levels n).LE ⟨999999,999999,999999,999999⟩ := by
    have h := (Residual.ranges_of_order hij hj hbad (Or.inl hr)).2.1
    simp only [Quad.LE] at h ⊢
    omega
  have hc := CommonPeaks.combined_valid ((CommonPeaks.lower_cases hij hj hbad).1 hr).1
  apply lt_of_not_ge
  intro h
  rcases upper hx hc ho (price_of_real_loss hs ht hu h) with hl|hl
  · exact (not_lt_of_ge (lower74 hij hj hbad hr)) hl
  · exact (not_lt_of_ge (lower132 hij hj hbad hr)) hl

end Erdos699.Peaks.Eight.Six2061
