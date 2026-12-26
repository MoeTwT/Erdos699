module

public import Erdos699.EightPrefix
public import Erdos699.EightPoly92

/-!
# Missing positions 2, 4 and 5 force a higher total level

The only multiplicities larger than 21 in the degree-92 witness are at
the three excluded positions. Its excess degree is 56.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Finset Nine

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 2500000

theorem gap_sum {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hs : ∀ p ∈ indices 8, pos p ≠ 2 ∧ pos p ≠ 4 ∧ pos p ≠ 5) :
    2666661 ≤ (levels n).sum := by
  obtain ⟨F,hF,hb,hv⟩ := P92.witness hij hj
  have hl := numerical (M:=204) (E:=56) (C:=4653) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  have hu : ∀ t : Fin 8, t.val ≠ 2 ∧ t.val ≠ 4 ∧ t.val ≠ 5 → P92.m t.val ≤ 21 :=
    by decide +kernel
  have hm (p : ℕ) (hp : p ∈ indices 8) : P92.m (pos p) ≤ 21 :=
    hu ⟨pos p,ht p⟩ (hs p hp)
  let w := (Quad.pack pos).map P92.m
  have hw : w.LE ⟨21,21,21,21⟩ :=
    ⟨hm 2 (by decide),hm 3 (by decide),hm 5 (by decide),hm 7 (by decide)⟩
  have hu' : w.sum ≤ 84 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw.1 hw.2.1) hw.2.2.1) hw.2.2.2
  have hu'' : w.dot (levels n) ≤ 21 * (levels n).sum := by
    have ha := Quad.dot_mono (levels n) hw
    simpa only [Quad.dot, Quad.sum, Nat.mul_add, Nat.mul_comm] using ha
  change 56*1000000 ≤ w.dot (levels n) + w.sum + 4653/100 at hl
  omega

end Erdos699.Peaks.Eight
