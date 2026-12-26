module

public import Erdos699.SevenJointSources
public import Erdos699.SevenForestWeight
public import Erdos699.SevenForest201

/-!
# The three truncated peak levels at offsets (2,0,1)

The degree-260 polynomial gives the weighted lower bound used by the
integer elimination. The analytic estimates are stated on the levels
minus one as required by the elimination certificate.
-/

@[expose] public section
namespace Erdos699.Seven.JointPade

theorem exclude201 {n : ℕ} (hn : 2^332200004 ≤ n) (hb : Bad n)
    (hs : AtSlots n 2 0 1) (ha : All 1000000 n Forest.sources201) : False := by
  obtain ⟨j, hj, hjn, hb⟩ := hb
  have hn7 : 7 ≤ n := by clear hn; omega
  have hw := Forest.weight012 (d := 1000000) (T := 25)
    hn (by decide) hj hjn hb (by decide : 2 < 7) (by decide : 0 < 7) (by decide : 1 < 7) hs
  clear hn
  change 169000000 ≤ 25 + 59*level 1000000 n 2 + 95*level 1000000 n 3 + 78*level 1000000 n 5 at hw
  exact Forest.forest201 (level_max hn7 1000000 2) (level_max hn7 1000000 3)
    (level_max hn7 1000000 5) (by omega) ha

end Erdos699.Seven.JointPade
