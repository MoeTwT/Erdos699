module

public import Erdos699.SevenJetDense
import all Erdos699.SevenJetDense
import all Erdos699.SevenJetPack

/-!
# The compact Taylor test for a nonnegative coefficient table
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Dense
open Pack

theorem valid_single {L : List (List ℕ)} {D h r s t : ℕ}
    (hd : degree (terms L) D) (hb : weight (terms L) * 9^D < 2^h)
    (hst : s+t < 7) (hh : 3 ≤ h) (hp : pack L h r s t 0 = 0) :
    Jet.valid (terms L) s (t+8-s) r = true := by
  have he := dense_mod (r:=r) hd hb hst hh
  have hx := (Pack.packed_mod L (h+1) r s t).trans he.symm
  rw [hp] at hx
  exact Pack.valid_of_packed hd (hb.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_succ h))) hst (by omega)
    (hx.eq_of_lt_of_lt (packed_lt _ _ _ _ _) (by positivity))

end Erdos699.Seven.Jet.Dense
