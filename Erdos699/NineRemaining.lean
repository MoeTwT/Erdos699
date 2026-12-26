module

public import Erdos699.NinePortfolio
public import Erdos699.NineRestrictions

/-!
# The remaining peak positions in column nine

There are 77 ordered vectors after imposing occupation of slots 0, 1, 2
and the shared degree-54 exclusion certificate. The enumeration is
checked on all four coordinates, each ranging from zero to eight.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Positions of the peaks for the primes 2, 3, 5 and 7, in that order. -/
def remaining : List Quad := [
  ⟨0,1,0,2⟩, ⟨0,1,2,3⟩, ⟨0,1,2,4⟩, ⟨0,1,2,5⟩, ⟨0,1,3,2⟩, ⟨0,1,4,2⟩,
  ⟨0,1,5,2⟩, ⟨0,1,6,2⟩, ⟨0,2,0,1⟩, ⟨0,2,1,3⟩, ⟨0,2,1,4⟩, ⟨0,2,1,5⟩,
  ⟨0,2,3,1⟩, ⟨0,2,4,1⟩, ⟨0,2,5,1⟩, ⟨0,2,6,1⟩, ⟨0,3,1,2⟩, ⟨0,3,2,1⟩,
  ⟨0,4,1,2⟩, ⟨0,4,2,1⟩, ⟨0,5,1,2⟩, ⟨0,5,2,1⟩, ⟨1,0,1,2⟩, ⟨1,0,2,3⟩,
  ⟨1,0,2,4⟩, ⟨1,0,3,2⟩, ⟨1,0,4,2⟩, ⟨1,0,5,2⟩, ⟨1,0,6,2⟩, ⟨1,0,7,2⟩,
  ⟨1,2,0,3⟩, ⟨1,2,0,4⟩, ⟨1,2,1,0⟩, ⟨1,2,3,0⟩, ⟨1,2,4,0⟩, ⟨1,2,5,0⟩,
  ⟨1,2,6,0⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩, ⟨1,4,0,2⟩, ⟨1,4,2,0⟩, ⟨2,0,1,3⟩,
  ⟨2,0,1,4⟩, ⟨2,0,2,1⟩, ⟨2,0,3,1⟩, ⟨2,0,4,1⟩, ⟨2,0,5,1⟩, ⟨2,0,6,1⟩,
  ⟨2,0,7,1⟩, ⟨2,1,0,3⟩, ⟨2,1,0,4⟩, ⟨2,1,2,0⟩, ⟨2,1,3,0⟩, ⟨2,1,4,0⟩,
  ⟨2,1,5,0⟩, ⟨2,1,6,0⟩, ⟨2,1,7,0⟩, ⟨2,3,0,1⟩, ⟨2,3,1,0⟩, ⟨2,4,0,1⟩,
  ⟨2,4,1,0⟩, ⟨3,0,1,2⟩, ⟨3,0,2,1⟩, ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩,
  ⟨3,2,1,0⟩, ⟨4,0,1,2⟩, ⟨4,0,2,1⟩, ⟨4,1,0,2⟩, ⟨4,1,2,0⟩, ⟨4,2,0,1⟩,
  ⟨4,2,1,0⟩, ⟨5,0,1,2⟩, ⟨5,0,2,1⟩, ⟨5,1,2,0⟩, ⟨5,2,1,0⟩]

theorem remaining_length : remaining.length = 77 := by decide +kernel

theorem remaining_nodup : remaining.Nodup := by decide +kernel

/-- Only the peaks at 2 and 5 may coincide. Only the peak at 5 may lie beyond slot 5. -/
theorem remaining_bounds {q : Quad} (hq : q ∈ remaining) :
    q.a < 6 ∧ q.b < 6 ∧ q.c < 8 ∧ q.d < 6 ∧
      q.a ≠ q.b ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d := by
  have h : ∀ p ∈ remaining, p.a < 6 ∧ p.b < 6 ∧ p.c < 8 ∧ p.d < 6 ∧
      p.a ≠ p.b ∧ p.a ≠ p.d ∧ p.b ≠ p.c ∧ p.b ≠ p.d ∧ p.c ≠ p.d := by decide +kernel
  exact h q hq

private abbrev occurs (q : Quad) (k : ℕ) : Prop :=
  q.a = k ∨ q.b = k ∨ q.c = k ∨ q.d = k

private theorem dispatch : ∀ a b c d : Fin 9,
    let q : Quad := ⟨a.val,b.val,c.val,d.val⟩
    occurs q 0 → occurs q 1 → occurs q 2 → q ∈ excluded ∨ q ∈ remaining := by
  decide +kernel

private theorem occurs_of_mem {n t : ℕ} {pos : ℕ → ℕ}
    (h : ∃ p ∈ indices 9, pos p = t ∧ 0 < low 9 1000000 n p) :
    occurs (Quad.pack pos) t := by
  obtain ⟨p,hp,he,_⟩ := h
  rw [show indices 9 = {2,3,5,7} by decide +kernel] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr (.inl he))
  · exact .inr (.inr (.inr he))

theorem mem_remaining {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining := by
  have hocc := (hr.2.2 pos ht hd).2.2.2
  have hcases := dispatch ⟨pos 2,ht 2⟩ ⟨pos 3,ht 3⟩ ⟨pos 5,ht 5⟩ ⟨pos 7,ht 7⟩
  exact (hcases (occurs_of_mem (hocc 0 (by decide))) (occurs_of_mem (hocc 1 (by decide)))
    (occurs_of_mem (hocc 2 (by decide)))).resolve_left (not_excluded hij hj ht hd hbad hr.1)

end Erdos699.Peaks.Nine.Portfolio
