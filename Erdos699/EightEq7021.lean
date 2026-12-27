module

public import Erdos699.EightEq7021Lower
public import Erdos699.EightEq7021Upper
public import Erdos699.EightCyclicClasses
public import Erdos699.EightResidualBounds
import all Erdos699.EightResidualBounds
import all Erdos699.EightCyclicClasses

/-!
# Excluding the order 7021 for every row

This removes the residue class 5,516,127 modulo 9,261,000.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

theorem order7021 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : residues n 3 = ⟨7,0,2,1⟩) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ := by rw [hw]; decide
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  exact Ord7021.impossible hij hj hbad ht hd hw (Ord7021.valid hin)

theorem progression7021 {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hr : n % 9261000 = 5516127) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain rfl := failure_ge_seven hi hij hj hbad
  apply hbad
  apply order7021 hij hj
  unfold residues
  rw [← Nat.mod_mod_of_dvd n (by decide : 2^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 3^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 5^3 ∣ 9261000),
      ← Nat.mod_mod_of_dvd n (by decide : 7^3 ∣ 9261000), hr]
  decide

end Erdos699.CyclicEight
