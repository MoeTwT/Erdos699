module

public import Erdos699.EightNext25Other
public import Erdos699.EightNext25Legacy
public import Erdos699.EightNext25Lower
public import Erdos699.EightHkAllPrices
public import Erdos699.EightCyclicClasses
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds
import all Erdos699.EightCyclicClasses

/-!
# Reducing order 0413 to eleven price bounds

Six bounds involve 2 and 5. Five more involve 2 and either 3 or 7.
The remaining estimates already hold for every placement.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 8192

namespace Erdos699.Peaks.Eight.Ord0413
open Nine Hk

theorem upper_at {n : ℕ} {w : Quad} (hin : JointSlots.Input n w)
    (h : OtherPrices (levels n)) (h25 : Next25.Rounded.Prices (levels n)) :
    Quad.dot ⟨75,26,52,34⟩ (levels n) < 136999762 ∨
    Quad.dot ⟨72,28,54,36⟩ (levels n) < 138999760 ∨
    Quad.dot ⟨109,53,111,67⟩ (levels n) < 246999498 ∨
    Quad.dot ⟨145,61,131,78⟩ (levels n) < 303999284 :=
  upper (valid_given (legacy_valid hin (Hk.pair_bounds hin)) (Hk.pole_prices hin) h h25)
    (levels_max (le_trans (by decide) hin.hn14))

end Erdos699.Peaks.Eight.Ord0413

namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

theorem order0413_of_prices {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨0,4,1,3⟩)
    (h : JointSlots.Input n ⟨0,4,1,3⟩ → Ord0413.OtherPrices (levels n))
    (h25 : JointSlots.Input n ⟨0,4,1,3⟩ → Hk.Next25.Rounded.Prices (levels n)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ := by rw [hw]; decide
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  rw [hw] at hin
  exact Ord0413.impossible hij hj hbad ht hd hw (Ord0413.upper_at hin (h hin) (h25 hin))

theorem progression0413_of_prices {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5217376)
    (h : JointSlots.Input n ⟨0,4,1,3⟩ → Ord0413.OtherPrices (levels n))
    (h25 : JointSlots.Input n ⟨0,4,1,3⟩ → Hk.Next25.Rounded.Prices (levels n)) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply hbad
  refine order0413_of_prices hij hj ?_ h h25
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000), hr]
  decide

end Erdos699.CyclicEight
