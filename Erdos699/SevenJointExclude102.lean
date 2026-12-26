module

public import Erdos699.SevenJoint102
public import Erdos699.SevenForestWeight
public import Erdos699.SevenForest102
public import Erdos699.SevenForestWide
public import Erdos699.SevenJet102B

/-!
# Exclusion using two weighted bounds at positions (1,0,2)

The original interpolation product supplies the first bound. The signed
pair of degree-145 tables supplies the second, with total degree 481
after multiplication by the coordinate factors.
-/

@[expose] public section
namespace Erdos699.Seven.JointPade

theorem exclude102 {n : ℕ} (hn : 2^332200004 ≤ n) (hb : Bad n)
    (hs : AtSlots n 1 0 2) (ha : All 1000000 n Forest.sources102) : False := by
  obtain ⟨j, hj, hjn, hb⟩ := hb
  have hn14 : 14 ≤ n := by clear hn; omega
  have hn7 : 7 ≤ n := by clear hn; omega
  have hw0 := Forest.weight102 (d := 1000000) (T := 25)
    hn (by decide) hj hjn hb (by decide : 1 < 7) (by decide : 0 < 7) (by decide : 2 < 7) hs
  change 152000000 ≤ 25 + 72*level 1000000 n 2 + 75*level 1000000 n 3 +
    64*level 1000000 n 5 at hw0
  have hw1 := Forest.weightWide (d := 1000000) (T := 100) (m := m102B)
    (M := 798) (D := 481) (B := 5868) (r := 180)
    hn hn14 (by decide +kernel) (by decide) (poly102B hj hjn hb)
    (by decide : 1 < 7) (by decide : 0 < 7) (by decide : 2 < 7) hs
  change 317000000 ≤ 100 + 136*level 1000000 n 2 + 180*level 1000000 n 3 +
    118*level 1000000 n 5 at hw1
  clear hn
  exact Forest.forest102 (level_max hn7 1000000 2) (level_max hn7 1000000 3)
    (level_max hn7 1000000 5) (by omega) (by omega) ha

end Erdos699.Seven.JointPade
