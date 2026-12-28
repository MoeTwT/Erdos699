module

public import Erdos699.EightOrdTwoTree0612
public import Erdos699.EightOrdTwoTree0216
public import Erdos699.EightOrdTwoValid
public import Erdos699.EightHighInterpolation

/-!
# Lower bounds on the four exponents in the orders 0612 and 0216

The same interpolation pair gives two different linear forms.
Applying each to the common upper estimates yields the bounds below.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

theorem Ord0612.levels_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,6,1,2⟩) (hin : JointSlots.Input n ⟨0,6,1,2⟩) :
    700000 ≤ (levels n).a ∧ 555000 ≤ (levels n).b ∧
    610000 ≤ (levels n).c ∧ 637000 ≤ (levels n).d ∧ 2720000 ≤ (levels n).sum :=
  Ord0612.bounds (OrdTwo.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord0612.main_bound hij hj hbad ht hd hw)

theorem Ord0216.levels_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,2,1,6⟩) (hin : JointSlots.Input n ⟨0,2,1,6⟩) :
    700000 ≤ (levels n).a ∧
    630000 ≤ (levels n).b ∧ 650000 ≤ (levels n).c ∧ 610001 ≤ (levels n).d ∧ 2720000 ≤ (levels n).sum :=
  Ord0216.bounds (OrdTwo.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord0216.main_bound hij hj hbad ht hd hw)

end Erdos699.Peaks.Eight
