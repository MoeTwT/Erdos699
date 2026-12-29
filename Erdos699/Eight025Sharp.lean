module

public import Erdos699.Eight025Ranges
public import Erdos699.Eight025Joint

/-!
# Residual estimates and a joint inequality for each of the three orders

The same numerical bounds are applied twice. For a lower estimate use
the vector after removing the shared prime powers. For an upper estimate
use the original vector, so that the ratio between the two remains visible.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Nine ShortSpan ShortSpan.Three CyclicEight

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 5000000

def weightFloor (w : Quad) : ℕ :=
  if w = ⟨5,1,0,2⟩ then 170259104 else if w = ⟨2,0,1,5⟩ then 170088072 else 169008788

theorem sharp025 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    (floor025 (residues n 3)).LE (score n j) ∧
    totalFloor (residues n 3) ≤ (score n j).sum ∧
    n^weightFloor (residues n 3) * sharedWeight n j ^ 1000000 < (j*(n-j))^87000000 := by
  have hw := slot_pack hij hj hbad
  have ht := slot_lt n
  have hd := slot_dvd n
  have hs : (Quad.pack (slot n)).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  have hn := high_height hij hj hbad (by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h)))
  have h := sharp_score hij hj hbad hr
  refine ⟨h.1,h.2,?_⟩
  have hu : (levels n).LE (levels n) := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hsum : ((residues n 3).map FlatThree.P87.m).sum = 259 := by
    rcases hr with r|r|r <;> rw [r] <;> decide +kernel
  rcases hr with r|r|r
  · apply joint_of_weight (U:=186911657) hij hj hbad hn hsum
    · rw [r]
      exact PeakBoundary.weight2015 hin hn hu
    rw [r]
    decide
  · apply joint_of_weight (U:=186740625) hij hj hbad hn hsum
    · rw [r]
      exact PeakBoundary.weight5102 hin hn hu
    rw [r]
    decide
  · apply joint_of_weight (U:=187990941) hij hj hbad hn hsum
    · rw [r]
      exact PeakBoundary.weight1025 hin hn hu
    rw [r]
    decide

theorem joint5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    n^170259104 * sharedWeight n j ^ 1000000 < (j*(n-j))^87000000 := by
  have h := (sharp025 hij hj hbad (Or.inr (Or.inl hr))).2.2
  rw [hr] at h
  exact h

end Erdos699.Peaks.Eight.Residual
