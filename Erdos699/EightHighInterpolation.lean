module

public import Erdos699.EightFirst
public import Erdos699.EightOrd0162Poly188

/-!
# Degree-188 interpolation for the orders 0612 and 0216

Both placements use the same four multiplicities as 0162. Their sum is
671, so the error term from rounding the four levels is unchanged.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private theorem degree188_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    {w : Quad} (hw : Quad.pack pos = w) :
    487000000 ≤ (w.map Ord0162.P188.m).dot (levels n) + (w.map Ord0162.P188.m).sum + 226 := by
  obtain ⟨F,hF,hb,hv⟩ := Ord0162.P188.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=1179) (E:=487) (C:=22684) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at hl
  exact hl

theorem Ord0612.main_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,6,1,2⟩) :
    486999103 ≤ Quad.dot ⟨227,72,202,170⟩ (levels n) := by
  have hl := degree188_bound hij hj hbad ht hd hw
  change 487000000 ≤ Quad.dot ⟨227,72,202,170⟩ (levels n) + 671 + 226 at hl
  clear * - hl
  omega

theorem Ord0216.main_bound {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,2,1,6⟩) :
    486999103 ≤ Quad.dot ⟨227,170,202,72⟩ (levels n) := by
  have hl := degree188_bound hij hj hbad ht hd hw
  change 487000000 ≤ Quad.dot ⟨227,170,202,72⟩ (levels n) + 671 + 226 at hl
  clear * - hl
  omega

end Erdos699.Peaks.Eight
