module

public import Erdos699.EightJetTruncate
public import Erdos699.JetBoundary

/-!
# Applying the unbounded degree estimate to the three placements

The four free orders are arbitrary. The occupied-row test is a single
inequality on four integers and can be used with any profile.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven

set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

variable {K : Type} [Field K] [CharZero K] {r : Fin 8 → ℕ} {F : Plane K}

def occupied (q r : Fin 8 → ℕ) := q 0*r 0 + q 1*r 1 + q 2*r 2 + q 5*r 5

def shortage (r : Fin 8 → ℕ) := (65-r 0) + (51-r 1) + (41-r 2) + (22-r 5)

private theorem by_part (q r : Fin 8 → ℕ) :
    (∑ i, q i * r i) = occupied q r + (q 3*r 3 + q 4*r 4 + q 6*r 6 + q 7*r 7) := by
  simp [occupied,Fin.sum_univ_succ]
  ring

theorem priced (q : Fin 8 → ℕ) (hfree : ∀ t ∈ free, q t ≤ 1000000)
    (hsmall : occupied q r + 1000000 * shortage r ≤ 52000000)
    (hf : F ≠ 0) (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    (∑ i, q i * r i) ≤ 1000000 * F.totalDegree := by
  have h := deficit hf hm
  have hd : load r + 52 ≤ F.totalDegree + shortage r := by
    simpa only [shortage,Nat.add_assoc] using h
  have hq : q 3*r 3 + q 4*r 4 + q 6*r 6 + q 7*r 7 ≤ 1000000 * load r := by
    rw [load_eq,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (hfree 3 (by decide)))
      (Nat.mul_le_mul_right _ (hfree 4 (by decide))))
      (Nat.mul_le_mul_right _ (hfree 6 (by decide))))
      (Nat.mul_le_mul_right _ (hfree 7 (by decide)))
  rw [by_part]
  have hx := Nat.mul_le_mul_left 1000000 hd
  rw [Nat.mul_add,Nat.mul_add] at hx
  omega

def test : Fin 4 → ℕ := ![720000,709300,713600,720000]

/-- At the specified occupied orders the degree estimate applies in all
three placements, without limiting the degree or the four free orders. -/
theorem three_placements {q : Fin 8 → ℕ}
    (hq : q = Boundary.demand test ![5,1,0,2] ∨ q = Boundary.demand test ![2,0,1,5] ∨
      q = Boundary.demand test ![1,0,2,5])
    (hr : ∀ t ∉ free, r t = core t) (hf : F ≠ 0)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)) :
    (∑ i, q i * r i) ≤ 1000000 * F.totalDegree := by
  refine priced (r:=r) (F:=F) q ?_ ?_ hf hm
  · rcases hq with rfl|rfl|rfl <;> decide +kernel
  · unfold occupied shortage
    rw [hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 5 (by decide)]
    rcases hq with rfl|rfl|rfl <;> decide +kernel

end Erdos699.JetCover.Grid.Seven
