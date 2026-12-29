module

public import Erdos699.EightSplitWeight
public import Erdos699.EightOrders68
import Erdos699.LayerCaps
import Erdos699.ProjectedPowers
import Erdos699.EightEarlyGridBounds
import Erdos699.EightStrongerWest

/-!
# A constant bound for the number of columns on any exceptional row

The first four triangle rows have the largest weights. Every surviving
placement has distinct peak positions, so it suffices to test the 24
permutations of those four weights. Three truncated pair estimates control
the near-extremal cases.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Nine Erdos699.CyclicEight

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1000000000

private def upper : List Quad := [
  ⟨139440,69300,45920,34230⟩,
  ⟨139440,69300,34230,45920⟩,
  ⟨139440,45920,69300,34230⟩,
  ⟨139440,45920,34230,69300⟩,
  ⟨139440,34230,69300,45920⟩,
  ⟨139440,34230,45920,69300⟩,
  ⟨69300,139440,45920,34230⟩,
  ⟨69300,139440,34230,45920⟩,
  ⟨69300,45920,139440,34230⟩,
  ⟨69300,45920,34230,139440⟩,
  ⟨69300,34230,139440,45920⟩,
  ⟨69300,34230,45920,139440⟩,
  ⟨45920,139440,69300,34230⟩,
  ⟨45920,139440,34230,69300⟩,
  ⟨45920,69300,139440,34230⟩,
  ⟨45920,69300,34230,139440⟩,
  ⟨45920,34230,139440,69300⟩,
  ⟨45920,34230,69300,139440⟩,
  ⟨34230,139440,69300,45920⟩,
  ⟨34230,139440,45920,69300⟩,
  ⟨34230,69300,139440,45920⟩,
  ⟨34230,69300,45920,139440⟩,
  ⟨34230,45920,139440,69300⟩,
  ⟨34230,45920,69300,139440⟩]

private theorem majorize :
    ∀ q ∈ placements68, ∃ u ∈ upper, (q.map (w 167)).LE u := by
  decide +kernel

private theorem arithmetic {u x : Quad} (hu : u ∈ upper)
    (hx : x.LE ⟨999999,999999,999999,999999⟩)
    (hp : x.a + x.b ≤ 1561714 ∧ x.a + x.c ≤ 1545400 ∧ x.a + x.d ≤ 1601243 ∧
      x.b + x.c ≤ 1490125 ∧ x.b + x.d ≤ 1874166 ∧ x.c + x.d ≤ 1524433)
    (ht : x.a + x.b + x.c ≤ 2230517 ∧ x.a + x.b + x.d ≤ 2387999 ∧
      x.a + x.c + x.d ≤ 2211833 ∧ x.b + x.c + x.d ≤ 2263991)
    (he1 : x.c ≤ 309892 ∨ x.d ≤ 977151)
    (he2 : x.c ≤ 370248 ∨ x.d ≤ 952424)
    (he3 : x.b ≤ 958554 ∨ x.d ≤ 727204) :
    u.dot x + u.sum + 10*374541/100 < 235101*1000000 := by
  simp only [Quad.LE] at hx
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hp
  obtain ⟨habc,habd,hacd,hbcd⟩ := ht
  simp only [upper, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Quad.dot, Quad.sum]
    omega

/-- At most 166 distinct integers, counting both endpoints, obey the
large-prime label and full-power conditions on any exceptional row. -/
theorem column_count {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {S : Finset ℕ} (hS : ∀ x ∈ S, Allowed n x) : S.card ≤ 166 := by
  by_contra! h
  have hl := weight_lower (R:=167) (M:=374541) (E:=235101) hij hj hbad hS (by decide)
    h (by decide +kernel) (by decide)
  have hm : residues n 3 ∈ placements68 := (cover68 hij hj hbad le_rfl (by decide)).2
  obtain ⟨u,hu,hle⟩ := majorize _ hm
  have hdot : ((residues n 3).map (w 167)).dot (levels n) ≤ u.dot (levels n) := by
    simpa only [Quad.dot, Nat.mul_comm] using Quad.dot_mono (levels n) hle
  have hsum : ((residues n 3).map (w 167)).sum ≤ u.sum :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hle.1 hle.2.1) hle.2.2.1) hle.2.2.2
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
  exact ha.not_ge (hl.trans (Nat.add_le_add_right (Nat.add_le_add hdot hsum) _))

end Erdos699.Peaks.Eight.SplitSieve
