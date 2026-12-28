module

public import Erdos699.EightTripleWindows
public import Erdos699.EightThreeGrowth
public import Erdos699.EightOrdThreeBounds
public import Erdos699.EightOrders68
import all Erdos699.EightResidualBounds

/-!
# Subset sums of the four exponents in the three placements

The same determinant estimates are used for each row. Its placement
selects the interpolation polynomial and hence the table of bounds.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan.Three
open Nine Slots

set_option Elab.async false
set_option maxHeartbeats 6500000


def table (w : Quad) : List ℕ :=
  if w = ⟨2,0,1,5⟩ then sums2015 else if w = ⟨5,1,0,2⟩ then sums5102 else sums1025

private theorem profile2015 {x : Quad}
    (h : 642000 ≤ x.a ∧ 612000 ≤ x.b ∧
      584000 ≤ x.c ∧ 550000 ≤ x.d ∧ 2754000 ≤ x.sum)
    (g : 1320000 ≤ x.a + x.b ∧ 1238000 ≤ x.a + x.c ∧
      1333000 ≤ x.b + x.c ∧ 2045000 ≤ x.a + x.b + x.c ∧
      1283000 ≤ x.a + x.d ∧ 1210000 ≤ x.b + x.d ∧
      1930000 ≤ x.a + x.b + x.d ∧ 1279000 ≤ x.c + x.d ∧
      2030000 ≤ x.a + x.c + x.d ∧ 1976000 ≤ x.b + x.c + x.d) :
    ThreeBounds x ∧ Profile sums2015 x := by
  constructor
  · unfold ThreeBounds
    omega
  unfold Quad.sum at h
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [readBound, sums2015, Mark.part, List.getD] <;> omega

private theorem profile5102 {x : Quad}
    (h : 590000 ≤ x.a ∧ 599000 ≤ x.b ∧
      561000 ≤ x.c ∧ 596000 ≤ x.d ∧ 2744000 ≤ x.sum)
    (g : 1257000 ≤ x.a + x.b ∧ 1155000 ≤ x.a + x.c ∧
      1365000 ≤ x.b + x.c ∧ 1975000 ≤ x.a + x.b + x.c ∧
      1276000 ≤ x.a + x.d ∧ 1232000 ≤ x.b + x.d ∧
      1923000 ≤ x.a + x.b + x.d ∧ 1367000 ≤ x.c + x.d ∧
      1999000 ≤ x.a + x.c + x.d ∧ 2067000 ≤ x.b + x.c + x.d) :
    ThreeBounds x ∧ Profile sums5102 x := by
  constructor
  · unfold ThreeBounds
    omega
  unfold Quad.sum at h
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [readBound, sums5102, Mark.part, List.getD] <;> omega

private theorem profile1025 {x : Quad}
    (h : 634000 ≤ x.a ∧ 617000 ≤ x.b ∧
      553000 ≤ x.c ∧ 522000 ≤ x.d ∧ 2726000 ≤ x.sum)
    (g : 1358000 ≤ x.a + x.b ∧ 1205000 ≤ x.a + x.c ∧
      1263000 ≤ x.b + x.c ∧ 2019000 ≤ x.a + x.b + x.c ∧
      1298000 ≤ x.a + x.d ∧ 1209000 ≤ x.b + x.d ∧
      1992000 ≤ x.a + x.b + x.d ∧ 1225000 ≤ x.c + x.d ∧
      1992000 ≤ x.a + x.c + x.d ∧ 1887000 ≤ x.b + x.c + x.d) :
    ThreeBounds x ∧ Profile sums1025 x := by
  constructor
  · unfold ThreeBounds
    omega
  unfold Quad.sum at h
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [readBound, sums1025, Mark.part, List.getD] <;> omega

theorem profile_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : placement (residues n 3)) :
    ThreeBounds (levels n) ∧ Profile (table (residues n 3)) (levels n) := by
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad (rfl : residues n 3 = residues n 3)
  have hs : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  have hin := JointSlots.input hij hj hbad hs (hd 2) (hd 3) (hd 5) (hd 7)
  rw [hw] at hin
  rcases hr with r|r|r
  · rw [r] at hw hin ⊢
    exact profile2015 (Ord2015.levels_lower hij hj hbad ht hd hw hin)
      (Ord2015.levels_subsets hij hj hbad ht hd hw hin)
  · rw [r] at hw hin ⊢
    exact profile5102 (Ord5102.levels_lower hij hj hbad ht hd hw hin)
      (Ord5102.levels_subsets hij hj hbad ht hd hw hin)
  · rw [r] at hw hin ⊢
    exact profile1025 (Ord1025.levels_lower hij hj hbad ht hd hw hin)
      (Ord1025.levels_subsets hij hj hbad ht hd hw hin)

end Erdos699.Peaks.Eight.ShortSpan.Three
