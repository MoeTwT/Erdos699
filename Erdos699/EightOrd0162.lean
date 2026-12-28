module

public import Erdos699.EightOrd0162Lower
public import Erdos699.EightOrd0162Upper
public import Erdos699.EightOrd0162Prices
public import Erdos699.EightCyclicClasses
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds
import all Erdos699.EightCyclicClasses

/-!
# Excluding the order 0162 for every row

This removes the residue class 2,256,256 modulo 9,261,000.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

theorem order0162 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨0,1,6,2⟩) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ := by rw [hw]; decide
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  rw [hw] at hin
  exact Ord0162.impossible hij hj hbad ht hd hw
    (Ord0162.upper_at hij hj hbad ht hd hw hin (Ord0162.proved_prices hin))

theorem progression0162 {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 2256256) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply hbad
  apply order0162 hij hj
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000), hr]
  decide

end Erdos699.CyclicEight
