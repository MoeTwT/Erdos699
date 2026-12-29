module

public import Erdos699.NineWeight

/-!
# Section bounds from a single occupied row

The count S is the sum of the orders at all the lattice points of row t.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo

set_option Elab.async false

def ContactLimit (d t S ℓ H : ℕ) : Prop :=
  ∀ K b e : ℕ, 16 ≤ K → K ≤ 2000 → d ≤ b → b ≤ 1000 → 3*b ≤ H →
    (H+25)*((t+1)*(K*(K+1)/2)) + 32000000*(K*S) <
      32000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2) →
    70000+b*1000000 ≤ e*K → 1000000 ≤ ℓ+2+e

theorem ContactLimit.lower {d t S ℓ H M : ℕ} (h : ContactLimit d t S ℓ H)
    (K b e : ℕ) (hk : 16 ≤ K) (hk' : K ≤ 2000) (hb : d ≤ b)
    (hb' : b ≤ 1000) (hh : 3*b ≤ H)
    (hg : (H+25)*((t+1)*(K*(K+1)/2)) + 32000000*(K*M) <
      32000000*((b+1)*(b+2)/2 - (b-d+1)*(b-d+2)/2))
    (he : 70000+b*1000000 ≤ e*K) (hs : S ≤ M) : 1000000 - 2 - e ≤ ℓ := by
  have hw := h K b e hk hk' hb hb' hh
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left K hs)) _) hg) he
  omega

end Erdos699.Peaks.Eight.Quint.Geo
