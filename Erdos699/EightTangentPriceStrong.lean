module

public import Erdos699.EightTangentPrice
public import Erdos699.EightBalance26Bounds
import all Erdos699.EightTangentPrice
import all Erdos699.EightSupport5102

/-! # An enlarged allowance for missing tangent factors

The four bounds used here hold for every failure at 5102, without
any hypothesis on the number of strong marks. Their positive integer
combination has coefficients 1115 times the vector (2,4,6,3).
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Slots Nine Residual TwentyFive.Balance
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

private theorem strong_levels {x : Quad} (h : Bounds26 x) :
    Quad.dot ⟨2,4,6,3⟩ x ≤ 10910101 := by
  have hu := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 53 h.base.p2) (Nat.mul_le_mul_left 27 h.base.p4))
    (Nat.add_le_add (Nat.mul_le_mul_left 61 h.rowB) (Nat.mul_le_mul_left 1305 h.upperC))
  clear h
  simp only [Quad.dot] at hu ⊢
  omega

theorem price_strong {n j F Z : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hf : 0 < F) (hb : F ≤ 2^3900 * Z * n^27)
    (hz : Z^1000000 ≤ n^89841)
    (hv : ∀ p t : ℕ, p.Prime → 8 ≤ p → t < 8 → top n 8 p ∣ n-t →
      orders t * depth n 8 p ≤ F.factorization p) : False := by
  have hh := raw (by clear * - hij hj; omega) hf hb hv
  have hc : 840^38 * (2^3900 * Z) ≤ (2:ℕ)^4280 * Z := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have hl := Ord5102.scaled (pos:=slot n) (m:=orders) (X:=Z) (Z:=89841)
    (large hij hj hbad) (by clear * - hij hj; omega) hz
    (hh.trans (Nat.mul_le_mul_right _ hc))
  rw [slot_pack hij hj hbad, hr, show (⟨5,1,0,2⟩ : Quad).map orders = ⟨2,4,6,3⟩
    by decide +kernel] at hl
  change 11000000 ≤ 89841 + Quad.dot ⟨2,4,6,3⟩ (levels n) + 15 + 42 at hl
  have hu := strong_levels (bounds26 hij hj hbad hr)
  clear * - hu hl
  omega

end Erdos699.Peaks.Eight.Quint.Pencil
