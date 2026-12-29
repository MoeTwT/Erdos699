module

public import Erdos699.EightSplitSieve
import Erdos699.LayerCaps
import Erdos699.ProjectedPowers
import Erdos699.EightEarlyGridBounds
import Erdos699.EightStrongerWest

/-!
# Separate larger-sieve bounds for all 68 placements

Each entry gives a bound for columns on one side of the midpoint.
The input to the sieve also counts their reflections and the two
endpoints. The finite check relates every surviving placement to a
numerical weight vector. The inequalities for these vectors hold for
arbitrary values of the four peak heights satisfying the stated bounds.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Nine Erdos699.CyclicEight

set_option Elab.async false
set_option maxHeartbeats 26000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1000000000

/-- Only the values on the 68 surviving placements are needed. -/
def cap : Quad → ℕ
  | ⟨0,1,2,3⟩ => 19
  | ⟨0,1,2,4⟩ => 14
  | ⟨0,1,3,2⟩ => 20
  | ⟨0,1,4,2⟩ => 15
  | ⟨0,1,5,2⟩ => 13
  | ⟨0,2,1,3⟩ => 19
  | ⟨0,2,1,4⟩ => 14
  | ⟨0,2,1,5⟩ => 12
  | ⟨0,2,1,6⟩ => 11
  | ⟨0,2,3,1⟩ => 22
  | ⟨0,2,4,1⟩ => 16
  | ⟨0,2,5,1⟩ => 14
  | ⟨0,3,1,2⟩ => 20
  | ⟨0,3,2,1⟩ => 22
  | ⟨0,4,1,2⟩ => 15
  | ⟨0,4,2,1⟩ => 16
  | ⟨0,5,1,2⟩ => 13
  | ⟨0,6,1,2⟩ => 12
  | ⟨1,0,2,3⟩ => 22
  | ⟨1,0,2,4⟩ => 15
  | ⟨1,0,2,5⟩ => 12
  | ⟨1,0,3,2⟩ => 32
  | ⟨1,2,0,3⟩ => 13
  | ⟨1,2,0,4⟩ => 11
  | ⟨1,2,0,5⟩ => 10
  | ⟨1,2,3,0⟩ => 41
  | ⟨1,2,4,0⟩ => 26
  | ⟨1,3,0,2⟩ => 14
  | ⟨1,3,2,0⟩ => 30
  | ⟨1,4,0,2⟩ => 11
  | ⟨1,4,2,0⟩ => 18
  | ⟨1,5,0,2⟩ => 10
  | ⟨1,5,2,0⟩ => 15
  | ⟨2,0,1,3⟩ => 19
  | ⟨2,0,1,5⟩ => 11
  | ⟨2,0,3,1⟩ => 80
  | ⟨2,0,4,1⟩ => 40
  | ⟨2,0,5,1⟩ => 31
  | ⟨2,1,0,3⟩ => 13
  | ⟨2,1,3,0⟩ => 82
  | ⟨2,1,4,0⟩ => 44
  | ⟨2,1,5,0⟩ => 36
  | ⟨2,3,0,1⟩ => 13
  | ⟨2,3,1,0⟩ => 25
  | ⟨2,4,1,0⟩ => 16
  | ⟨2,5,1,0⟩ => 13
  | ⟨3,0,1,2⟩ => 23
  | ⟨3,0,2,1⟩ => 56
  | ⟨3,0,4,1⟩ => 21
  | ⟨3,1,0,2⟩ => 12
  | ⟨3,1,2,0⟩ => 57
  | ⟨3,1,4,0⟩ => 22
  | ⟨3,2,0,1⟩ => 13
  | ⟨3,2,1,0⟩ => 27
  | ⟨4,0,1,2⟩ => 16
  | ⟨4,0,2,1⟩ => 30
  | ⟨4,0,3,1⟩ => 19
  | ⟨4,1,2,0⟩ => 31
  | ⟨4,1,3,0⟩ => 20
  | ⟨4,2,1,0⟩ => 18
  | ⟨5,0,1,2⟩ => 14
  | ⟨5,0,2,1⟩ => 23
  | ⟨5,1,0,2⟩ => 9
  | ⟨5,1,2,0⟩ => 24
  | ⟨5,2,0,1⟩ => 10
  | ⟨5,2,1,0⟩ => 15
  | ⟨6,0,2,1⟩ => 20
  | ⟨6,1,2,0⟩ => 21
  | _ => 82

theorem cap_sum : (placements68.map cap).sum = 1491 := by decide +kernel

theorem cap_025 : cap ⟨5,1,0,2⟩ = 9 ∧ cap ⟨2,0,1,5⟩ = 11 ∧ cap ⟨1,0,2,5⟩ = 12 := by
  decide +kernel

private def rows : List (Quad × ℕ) := [
  (⟨34440,16800,10920,7980⟩,42),
  (⟨26040,12600,8120,4536⟩,32),
  (⟨36120,17640,8400,11480⟩,44),
  (⟨27720,13440,4872,8680⟩,34),
  (⟨24360,11760,3360,7560⟩,30),
  (⟨34440,10920,16800,7980⟩,42),
  (⟨26040,8120,12600,4536⟩,32),
  (⟨22680,7000,10920,3080⟩,28),
  (⟨21000,6440,10080,2280⟩,26),
  (⟨39480,12600,9240,19320⟩,48),
  (⟨29400,9240,5208,14280⟩,36),
  (⟨26040,8120,3640,12600⟩,32),
  (⟨36120,8400,17640,11480⟩,44),
  (⟨39480,9240,12600,19320⟩,48),
  (⟨27720,4872,13440,8680⟩,34),
  (⟨29400,5208,9240,14280⟩,36),
  (⟨24360,3360,11760,7560⟩,30),
  (⟨22680,2520,10920,7000⟩,28),
  (⟨19320,39480,12600,9240⟩,48),
  (⟨13440,27720,8680,4872⟩,34),
  (⟨10920,22680,7000,3080⟩,28),
  (⟨27720,56280,13440,18200⟩,68),
  (⟨11760,7560,24360,5460⟩,30),
  (⟨10080,6440,21000,3528⟩,26),
  (⟨9240,5880,19320,2520⟩,24),
  (⟨35280,23240,17220,71400⟩,86),
  (⟨22680,14840,8568,46200⟩,56),
  (⟨12600,5880,26040,8120⟩,32),
  (⟨26040,12600,17080,52920⟩,64),
  (⟨10080,3528,21000,6440⟩,26),
  (⟨15960,5880,10360,32760⟩,40),
  (⟨9240,2520,19320,5880⟩,24),
  (⟨13440,3920,8680,27720⟩,34),
  (⟨10920,34440,16800,7980⟩,42),
  (⟨6440,21000,10080,2800⟩,26),
  (⟨45080,136920,33600,68040⟩,164),
  (⟨22680,69720,13272,34440⟩,84),
  (⟨17640,54600,8400,26880⟩,66),
  (⟨7560,11760,24360,5460⟩,30),
  (⟨46200,69720,34440,140280⟩,168),
  (⟨24920,37800,14616,76440⟩,92),
  (⟨20440,31080,9800,63000⟩,76),
  (⟨7560,5460,24360,11760⟩,30),
  (⟨14280,10500,21840,44520⟩,54),
  (⟨9240,5208,14280,29400⟩,36),
  (⟨7560,3360,11760,24360⟩,30),
  (⟨9660,41160,20160,13160⟩,50),
  (⟨23520,96600,31640,47880⟩,116),
  (⟨8820,37800,6888,18480⟩,46),
  (⟨5040,10920,22680,7000⟩,28),
  (⟨23940,48720,32200,98280⟩,118),
  (⟨9240,19320,7224,39480⟩,48),
  (⟨5460,7560,24360,11760⟩,30),
  (⟨11340,15400,23520,47880⟩,58),
  (⟨5208,29400,14280,9240⟩,36),
  (⟨9912,52920,17080,26040⟩,64),
  (⟨6216,34440,7980,16800⟩,42),
  (⟨10248,26880,17640,54600⟩,66),
  (⟨6552,17640,8400,36120⟩,44),
  (⟨5880,10360,15960,32760⟩,40),
  (⟨3640,26040,12600,8120⟩,32),
  (⟨6160,41160,13160,20160⟩,50),
  (⟨2240,8400,17640,5320⟩,22),
  (⟨6440,21000,13720,42840⟩,52),
  (⟨2520,5880,19320,9240⟩,24),
  (⟨3920,8680,13440,27720⟩,34),
  (⟨4440,36120,11480,17640⟩,44),
  (⟨4680,18480,12040,37800⟩,46)]

private theorem certificate :
    ∀ q ∈ placements68, let R := 2*cap q+4
    (q.map (w R),R) ∈ rows ∧ (∑ t ∈ Finset.range 8, w R t) = 2283*R-6720 ∧
      (1443*R-5880)+(R-1)*840 = 2283*R-6720 := by
  decide +kernel

private def fits (x : Quad) (v : Quad × ℕ) : Prop :=
  v.1.dot x + v.1.sum + 10*(2283*v.2-6720)/100 < (1443*v.2-5880)*1000000

private theorem arithmetic {x : Quad} {v : Quad × ℕ} (hu : v ∈ rows)
    (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hp : x.a + x.b ≤ 1561714 ∧ x.a + x.c ≤ 1545400 ∧ x.a + x.d ≤ 1601243 ∧
      x.b + x.c ≤ 1490125 ∧ x.b + x.d ≤ 1874166 ∧ x.c + x.d ≤ 1524433)
    (ht : x.a + x.b + x.c ≤ 2230517 ∧ x.a + x.b + x.d ≤ 2387999 ∧
      x.a + x.c + x.d ≤ 2211833 ∧ x.b + x.c + x.d ≤ 2263991)
    (he1 : x.c ≤ 309892 ∨ x.d ≤ 977151)
    (he2 : x.c ≤ 370248 ∨ x.d ≤ 952424)
    (he3 : x.b ≤ 958554 ∨ x.d ≤ 727204) :
    fits x v := by
  simp only [Quad.LE] at hx
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hp
  obtain ⟨habc,habd,hacd,hbcd⟩ := ht
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [fits, Quad.dot, Quad.sum]
    omega

theorem column_cap {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {S : Finset ℕ} (hS : ∀ x ∈ S, Allowed n x) : S.card ≤ 2 * cap (residues n 3) + 3 := by
  by_contra! h
  have hm : residues n 3 ∈ placements68 := (cover68 hij hj hbad le_rfl (by decide)).2
  obtain ⟨hu,hm',he⟩ := certificate _ hm
  have hl := weight_lower hij hj hbad hS (by omega : 0 < 2*cap (residues n 3)+4) h hm' he
  obtain ⟨habc,_,hacd,hbcd⟩ := ProjectedPowers.triple_of_failure hij hj hbad
  have hn14 : 14 ≤ n := by omega
  have hn9 : 9 ≤ n := by omega
  have hn := large hij hj hbad
  have he1 : (levels n).c ≤ 309892 ∨ (levels n).d ≤ 977151 :=
    (Grid.StrongerWest.verified hn hn14 _
      (by decide +kernel : (5,7,309892,977151) ∈ Grid.StrongerWest.edges)).imp
      ((Envelope.compare (by decide : 0 < 5)).trans ·) ((Envelope.compare (by decide : 0 < 7)).trans ·)
  have he2 := ProjectedPowers.window_cut hn (by decide : 9 ≤ 14)
    (by decide +kernel : (5,7,370248,952424) ∈ ProjectedPowers.edges)
  have he3 := Grid.edge hn hn14 (by decide : 0 < 3) (by decide : 0 < 7)
    (by decide +kernel : (3,7,958554,727204) ∈ Grid.edges)
  have ha := arithmetic hu (levels_max hn9) (ProjectedPowers.pair_of_failure hij hj hbad)
    ⟨habc,Layers.triple237_of_failure hij hj hbad,hacd,hbcd⟩ he1
    (he2.imp (fun h => h.trans (by decide)) (fun h => h.trans (by decide))) he3
  exact (Nat.not_lt_of_ge hl) ha

end Erdos699.Peaks.Eight.SplitSieve
