module

public import Erdos699.SevenJoint021
public import Erdos699.SevenForestWeight
public import Erdos699.SevenForest021
public import Erdos699.SevenForestWide
public import Erdos699.SevenJet021F

/-!
# Exclusion using interpolation at positions (0,2,1)

The degree-246 interpolation table has total degree 960 after
multiplication by the coordinate factors.
-/

@[expose] public section
namespace Erdos699.Seven.JointPade

theorem exclude021 {n : ℕ} (hn : 2^900000000 ≤ n) (hb : Bad n)
    (hs : AtSlots n 0 2 1) (ha : All 1000000 n Forest.sources021) : False := by
  obtain ⟨j, hj, hjn, hb⟩ := hb
  have hn14 : 14 ≤ n := by clear hn; omega
  have hn7 : 7 ≤ n := by clear hn; omega
  have hw0 := Forest.weight102 (d := 1000000) (T := 6)
    hn (by decide) hj hjn hb (by decide : 0 < 7) (by decide : 2 < 7) (by decide : 1 < 7) hs
  change 152000000 ≤ 6 + 75*level 1000000 n 2 + 64*level 1000000 n 3 +
    72*level 1000000 n 5 at hw0
  have hw1 := Forest.weightWide (d := 1000000) (T := 32) (m := m021F)
    (M := 1599) (D := 960) (B := 16000) (r := 344)
    hn hn14 (by decide +kernel) (by decide) (poly021F hj hjn hb)
    (by decide : 0 < 7) (by decide : 2 < 7) (by decide : 1 < 7) hs
  change 639000000 ≤ 32 + 344*level 1000000 n 2 + 242*level 1000000 n 3 +
    288*level 1000000 n 5 at hw1
  clear hn
  exact Forest.forest021 (level_max hn7 1000000 2) (level_max hn7 1000000 3)
    (level_max hn7 1000000 5) (by omega) (by omega) ha

end Erdos699.Seven.JointPade
