module

public import Erdos699.Eight025Sharp

/-!
# Consequences for the column, the shared powers and four rows of gcds

The shared mass counts the largest shared power at each of the four
peaks. The common divisor at an offset also includes all large prime
powers, even if they occur at different labels of the same row.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Residual
open Nine ShortSpan ShortSpan.Three Finset FlatThree.P87

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 3500000

theorem mass_to_weight {n j : ℕ} (hr : Three.placement (Quad.pack (slot n))) :
    sharedMass n j ^ 33 ≤ sharedWeight n j := by
  have hm : Quad.LE ⟨33,33,33,33⟩ ((Quad.pack (slot n)).map m) := by
    rcases hr with e|e|e <;> rw [e] <;> decide +kernel
  unfold sharedMass sharedWeight
  rw [← prod_pow]
  apply prod_le_prod
  intro p hp
  apply Nat.pow_le_pow_right (pow_pos (mem_filter.mp hp).2.pos _)
  rcases four_cases hp with rfl|rfl|rfl|rfl
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2.1
  exact hm.2.2.2

def columnFloor (w : Quad) : ℕ :=
  if w = ⟨5,1,0,2⟩ then 957001 else if w = ⟨2,0,1,5⟩ then 955035 else 942629

def massCeiling (w : Quad) : ℕ :=
  if w = ⟨5,1,0,2⟩ then 113361 else if w = ⟨2,0,1,5⟩ then 118544 else 151249

theorem column_and_mass {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    n^columnFloor (residues n 3) < j^1000000 ∧
    sharedMass n j ^ 1000000 < n^massCeiling (residues n 3) := by
  have h := (sharp025 hij hj hbad hr).2.2
  have h0 : 0 < n := by omega
  have ht : 87 * columnFloor (residues n 3) + 87000000 ≤ weightFloor (residues n 3) ∧
      174000000 ≤ weightFloor (residues n 3) + 33 * massCeiling (residues n 3) := by
    rcases hr with e|e|e <;> rw [e] <;> decide
  constructor
  · by_contra! hs
    have hw : 0 < sharedWeight n j := prod_pos fun _ hp =>
      pow_pos (pow_pos (mem_filter.mp hp).2.pos _) _
    apply h.not_ge
    rw [mul_pow]
    apply (Nat.mul_le_mul_right _ (le_of_eq (show j^87000000 = (j^1000000)^87
      by rw [← pow_mul]))).trans
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left hs 87) (Nat.pow_le_pow_left (Nat.sub_le n j) _)).trans
    rw [← pow_mul,← pow_add,Nat.mul_comm (columnFloor _)]
    exact (Nat.pow_le_pow_right h0 ht.1).trans (Nat.le_mul_of_pos_right _ (pow_pos hw _))
  · by_contra! hs
    have hmw := mass_to_weight (n:=n) (j:=j) (by rw [slot_pack hij hj hbad]; exact hr)
    apply h.not_ge
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega : j ≤ n) (Nat.sub_le n j)) _).trans
    rw [mul_pow,← pow_add]
    apply (Nat.pow_le_pow_right h0 ht.2).trans
    rw [pow_add]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.pow_le_pow_left hmw 1000000)
    rw [Nat.mul_comm 33,pow_mul,← pow_mul (sharedMass n j), Nat.mul_comm 33, pow_mul]
    exact Nat.pow_le_pow_left hs _

end Erdos699.Peaks.Eight.Residual
