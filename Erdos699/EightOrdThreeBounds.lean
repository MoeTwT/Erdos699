module

public import Erdos699.Eight025Interpolation
public import Erdos699.EightOrdThreeValid
public import Erdos699.EightOrdThreeTree2015
public import Erdos699.EightOrdThreeTree5102
public import Erdos699.EightOrdThreeTree1025

/-!
# Bounds for every subset of the four levels at positions 0, 1, 2 and 5

The three placements have the same set of positions. We apply the appropriate
permutations of the interpolation multiplicities to the common upper estimates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

theorem Ord2015.levels_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,1,5⟩) (hin : JointSlots.Input n ⟨2,0,1,5⟩) :
    642000 ≤ (levels n).a ∧
    612000 ≤ (levels n).b ∧
    584000 ≤ (levels n).c ∧
    550000 ≤ (levels n).d ∧
    2754000 ≤ (levels n).sum :=
  Ord2015.bounds (OrdThree.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord2015.main_bound hij hj hbad ht hd hw)

theorem Ord2015.levels_subsets {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,1,5⟩) (hin : JointSlots.Input n ⟨2,0,1,5⟩) :
    1320000 ≤ (levels n).a + (levels n).b ∧
    1238000 ≤ (levels n).a + (levels n).c ∧
    1333000 ≤ (levels n).b + (levels n).c ∧
    2045000 ≤ (levels n).a + (levels n).b + (levels n).c ∧
    1283000 ≤ (levels n).a + (levels n).d ∧
    1210000 ≤ (levels n).b + (levels n).d ∧
    1930000 ≤ (levels n).a + (levels n).b + (levels n).d ∧
    1279000 ≤ (levels n).c + (levels n).d ∧
    2030000 ≤ (levels n).a + (levels n).c + (levels n).d ∧
    1976000 ≤ (levels n).b + (levels n).c + (levels n).d :=
  Ord2015.subsets (OrdThree.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord2015.main_bound hij hj hbad ht hd hw)

theorem Ord5102.levels_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨5,1,0,2⟩) (hin : JointSlots.Input n ⟨5,1,0,2⟩) :
    590000 ≤ (levels n).a ∧
    599000 ≤ (levels n).b ∧
    561000 ≤ (levels n).c ∧
    596000 ≤ (levels n).d ∧
    2744000 ≤ (levels n).sum :=
  Ord5102.bounds (OrdThree.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord5102.main_bound hij hj hbad ht hd hw)
    (Ord5102.trim_bound hij hj hbad ht hd hw)

theorem Ord5102.levels_subsets {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨5,1,0,2⟩) (hin : JointSlots.Input n ⟨5,1,0,2⟩) :
    1257000 ≤ (levels n).a + (levels n).b ∧
    1155000 ≤ (levels n).a + (levels n).c ∧
    1365000 ≤ (levels n).b + (levels n).c ∧
    1975000 ≤ (levels n).a + (levels n).b + (levels n).c ∧
    1276000 ≤ (levels n).a + (levels n).d ∧
    1232000 ≤ (levels n).b + (levels n).d ∧
    1923000 ≤ (levels n).a + (levels n).b + (levels n).d ∧
    1367000 ≤ (levels n).c + (levels n).d ∧
    1999000 ≤ (levels n).a + (levels n).c + (levels n).d ∧
    2067000 ≤ (levels n).b + (levels n).c + (levels n).d :=
  Ord5102.subsets (OrdThree.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord5102.main_bound hij hj hbad ht hd hw)
    (Ord5102.trim_bound hij hj hbad ht hd hw)

theorem Ord1025.levels_lower {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,5⟩) (hin : JointSlots.Input n ⟨1,0,2,5⟩) :
    634000 ≤ (levels n).a ∧
    617000 ≤ (levels n).b ∧
    553000 ≤ (levels n).c ∧
    522000 ≤ (levels n).d ∧
    2726000 ≤ (levels n).sum :=
  Ord1025.bounds (OrdThree.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord1025.main_bound hij hj hbad ht hd hw)
    (Ord1025.trim_bound hij hj hbad ht hd hw)

theorem Ord1025.levels_subsets {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,5⟩) (hin : JointSlots.Input n ⟨1,0,2,5⟩) :
    1358000 ≤ (levels n).a + (levels n).b ∧
    1205000 ≤ (levels n).a + (levels n).c ∧
    1263000 ≤ (levels n).b + (levels n).c ∧
    2019000 ≤ (levels n).a + (levels n).b + (levels n).c ∧
    1298000 ≤ (levels n).a + (levels n).d ∧
    1209000 ≤ (levels n).b + (levels n).d ∧
    1992000 ≤ (levels n).a + (levels n).b + (levels n).d ∧
    1225000 ≤ (levels n).c + (levels n).d ∧
    1992000 ≤ (levels n).a + (levels n).c + (levels n).d ∧
    1887000 ≤ (levels n).b + (levels n).c + (levels n).d :=
  Ord1025.subsets (OrdThree.valid hin) (levels_max (le_trans (by decide) hin.hn14))
    (Ord1025.main_bound hij hj hbad ht hd hw)
    (Ord1025.trim_bound hij hj hbad ht hd hw)

end Erdos699.Peaks.Eight
