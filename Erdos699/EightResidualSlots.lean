module

public import Erdos699.EightResidualCarry
public import Erdos699.EightSpacing
import all Erdos699.EightSpacing

/-!
# Canonical peak positions and the part still left after sharing
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine

set_option Elab.async false

def slot (n p : ℕ) := n % top n 8 p

theorem slot_lt (n p : ℕ) : slot n p < 8 := by
  obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
  by_cases hn : 8 ≤ n
  · have he : slot n p = t % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt ht)
  exact (Nat.mod_le n _).trans_lt (by omega)

theorem slot_dvd (n p : ℕ) : top n 8 p ∣ n-slot n p := Nat.dvd_sub_mod n

def part (n j p : ℕ) := remainderPow n j (slot n p) p

theorem slot_pack {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    Quad.pack (slot n) = residues n 3 :=
  (residues_eq_pack hij hj hbad le_rfl (by decide)).symm

end Erdos699.Peaks.Eight.Residual
