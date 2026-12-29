module

public import Erdos699.EightResidualSlots
public import Erdos699.EightOrders68
public import Erdos699.EightSeven2071Poly125

/-!
# The degree-125 inequality without fixing the placement

At two distinct primes the leading weights may reach 155 and 138.
Every other weight is at most 125. Charge the excess to the largest
coordinate and the largest sum of two different coordinates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Span
open Nine Seven2071 Erdos699.CyclicEight

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000000000

def high (x : Quad) := max (max x.a x.b) (max x.c x.d)

def pair (x : Quad) :=
  max (max (x.a+x.b) (x.a+x.c)) (max (max (x.a+x.d) (x.b+x.c)) (max (x.b+x.d) (x.c+x.d)))

private def weights : List Quad := [
  ⟨155,138,125,125⟩, ⟨155,125,138,125⟩, ⟨155,125,125,138⟩,
  ⟨138,155,125,125⟩, ⟨125,155,138,125⟩, ⟨125,155,125,138⟩,
  ⟨138,125,155,125⟩, ⟨125,138,155,125⟩, ⟨125,125,155,138⟩,
  ⟨138,125,125,155⟩, ⟨125,138,125,155⟩, ⟨125,125,138,155⟩]

private theorem majorants : ∀ w ∈ placements68,
    ∃ z ∈ weights, (w.map P125.m).LE z := by decide +kernel

private theorem cap {x z : Quad} (hz : z ∈ weights) :
    z.dot x ≤ 125*x.sum + 17*high x + 13*pair x := by
  have ha : x.a ≤ high x := (le_max_left _ _).trans (le_max_left _ _)
  have hb : x.b ≤ high x := (le_max_right _ _).trans (le_max_left _ _)
  have hc : x.c ≤ high x := (le_max_left _ _).trans (le_max_right _ _)
  have hd : x.d ≤ high x := (le_max_right _ _).trans (le_max_right _ _)
  have hv : max (max (x.a+x.b) (x.a+x.c))
      (max (max (x.a+x.d) (x.b+x.c)) (max (x.b+x.d) (x.c+x.d))) ≤ pair x := le_rfl
  simp only [max_le_iff] at hv
  simp only [weights, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Quad.dot, Quad.sum] <;> omega

theorem weight {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    343999359 ≤ 125*(levels n).sum + 17*high (levels n) + 13*pair (levels n) := by
  obtain ⟨F,hF,hb,hv⟩ := P125.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=845) (E:=344) (C:=9849) hij hj hbad
    (Residual.slot_lt n) (Residual.slot_dvd n) hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [Residual.slot_pack hij hj hbad] at hl
  have hpos : residues n 3 ∈ placements68 :=
    (cover68 hij hj hbad le_rfl (by decide)).2
  obtain ⟨z,hz,hsub⟩ := majorants _ hpos
  have hm₀ : ((residues n 3).map P125.m).dot (levels n) ≤ z.dot (levels n) := by
    simpa only [Quad.dot, Nat.mul_comm] using Quad.dot_mono (levels n) hsub
  have hm := hm₀.trans (cap hz)
  have hs : ((residues n 3).map P125.m).sum ≤ 543 := by
    have hzs : ∀ w ∈ weights, w.sum = 543 := by decide +kernel
    have he := hzs z hz
    clear * - hsub he
    simp only [Quad.LE, Quad.sum] at *
    omega
  clear * - hs hl hm
  omega

end Erdos699.Peaks.Eight.Span
