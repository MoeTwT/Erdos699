module

public import Erdos699.SevenJointSources
public import Erdos699.SevenForestWeight
public import Erdos699.SevenForest120
public import Erdos699.SevenJetWeight120A

/-!
# The three truncated peak levels at offsets (1,2,0)

The weighted bounds are combined with the analytic estimates on the
three levels minus one.
-/

@[expose] public section
namespace Erdos699.Seven.JointPade

theorem exclude120 {n : ℕ} (hn : 2^332200004 ≤ n) (hb : Bad n)
    (hs : AtSlots n 1 2 0) (ha : All 1000000 n Forest.sources120) : False := by
  obtain ⟨j, hj, hjn, hb⟩ := hb
  have hn7 : 7 ≤ n := by clear hn; omega
  have hw0 := Forest.weight102 (d := 1000000) (T := 25)
    hn (by decide) hj hjn hb (by decide : 1 < 7) (by decide : 2 < 7) (by decide : 0 < 7) hs
  change 152000000 ≤ 25 + 72*level 1000000 n 2 + 64*level 1000000 n 3 +
    75*level 1000000 n 5 at hw0
  have hw1 := Forest.weight120A (d := 1000000) (T := 100)
    hn (by decide) hj hjn hb (by decide : 1 < 7) (by decide : 2 < 7) (by decide : 0 < 7) hs
  change 198000000 ≤ 100 + 82*level 1000000 n 2 + 72*level 1000000 n 3 +
    118*level 1000000 n 5 at hw1
  clear hn
  exact Forest.forest120 (level_max hn7 1000000 2) (level_max hn7 1000000 3)
    (level_max hn7 1000000 5) (by omega) (by omega) ha

end Erdos699.Seven.JointPade
