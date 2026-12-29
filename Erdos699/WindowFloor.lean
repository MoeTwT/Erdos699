module

public import Erdos699.EightWindowCaps
public import Erdos699.EightProfileBox
public import Erdos699.LayerCaps
import all Erdos699.EightAbsProfile
import Erdos699.EightTriple
import Erdos699.EightAPBridge

/-!
# A lower bound in each coordinate of a staggered cell

If the two complementary coordinates have sum at most B, a bound on
the remaining coordinate l gives a new lower bound on k. The surplus
of the total above 2470584 occurs on both sides and can be discarded.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.WindowCaps
open Slots Nine ProfileCover ProfileSpeed
open ProfileSpeed.Refined (Cell)

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

/-- Each coordinate uses the fixed bound, the local bound, and all
three ways to choose a complementary pair. -/
def refineFloors (r lo : Quad) (ab ac ad bc bd cd : ℕ) : Quad :=
  ⟨max (max lo.a (lower r.a))
      (max (2470584 - bc - r.d/4)
        (max (2470584 - bd - r.c/4) (2470584 - cd - r.b/4))),
   max (max lo.b (lower r.b))
      (max (2470584 - ac - r.d/4)
        (max (2470584 - ad - r.c/4) (2470584 - cd - r.a/4))),
   max (max lo.c (lower r.c))
      (max (2470584 - ab - r.d/4)
        (max (2470584 - ad - r.b/4) (2470584 - bd - r.a/4))),
   max (max lo.d (lower r.d))
      (max (2470584 - ab - r.c/4)
        (max (2470584 - ac - r.b/4) (2470584 - bc - r.a/4)))⟩

def floors (r : Quad) : Quad :=
  refineFloors r ⟨98584,152584,82585,169751⟩ 1632611 1581666 1664957 1535833 1878019 1598909

/-- A common lower bound at the four primes. -/
def floorAt (t : Cell) :=
  let z := floors (reconstructed t)
  min (min z.a z.b) (min z.c z.d)

/-- The uniform lower bound survives all the refinements. -/
theorem basic (t : Cell) : 82585 ≤ floorAt t := by
  have step {x y z : ℕ} (h : 82585 ≤ x) : 82585 ≤ max (max x y) z :=
    h.trans ((le_max_left _ _).trans (le_max_left _ _))
  exact le_min (le_min (step (by decide)) (step (by decide)))
    (le_min (step le_rfl) (step (by decide)))

/-- A pair cap on the other two coordinates leaves at least this
much for k. The remaining coordinate l may vary within the cell. -/
theorem complement {S B T k l R : ℕ} (hs : T ≤ S) (hp : S ≤ B+k+l)
    (hl : 4*l + T ≤ S + R) : T - B - R/4 ≤ k := by
  omega

private theorem upper {x : Quad} (hp : pairedBounds x) :
    let r := reconstructed (pairedProfile x)
    4*x.a + 2470584 ≤ x.sum + r.a ∧ 4*x.b + 2470584 ≤ x.sum + r.b ∧
    4*x.c + 2470584 ≤ x.sum + r.c ∧ 4*x.d + 2470584 ≤ x.sum + r.d := by
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := frame hp (profile_good hp)
  simp only [reconstructed]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Transfer six arbitrary pair bounds and four individual lower bounds
to a single cell. The vector need not be realized by a row. -/
theorem refine_spec {x lo : Quad} {ab ac ad bc bd cd : ℕ} (hp : pairedBounds x)
    (h23 : x.a+x.b ≤ ab) (h25 : x.a+x.c ≤ ac) (h27 : x.a+x.d ≤ ad)
    (h35 : x.b+x.c ≤ bc) (h37 : x.b+x.d ≤ bd) (h57 : x.c+x.d ≤ cd)
    (hl : lo.LE x) :
    (refineFloors (reconstructed (pairedProfile x)) lo ab ac ad bc bd cd).LE x := by
  obtain ⟨h2,h3,h5,h7⟩ := hl
  obtain ⟨ua,ub,uc,ud⟩ := upper hp
  obtain ⟨la,lb,lc,ld⟩ := coord hp
  have hs := hp.1
  simp only [Quad.map, cap] at la lb lc ld
  simp only [refineFloors, Quad.LE, max_le_iff, lower]
  refine ⟨⟨⟨h2,by omega⟩,?_,?_,?_⟩,⟨⟨h3,by omega⟩,?_,?_,?_⟩,
    ⟨⟨h5,by omega⟩,?_,?_,?_⟩,⟨⟨h7,by omega⟩,?_,?_,?_⟩⟩
  · exact complement hs (by unfold Quad.sum; omega) ud
  · exact complement hs (by unfold Quad.sum; omega) uc
  · exact complement hs (by unfold Quad.sum; omega) ub
  · exact complement hs (by unfold Quad.sum; omega) ud
  · exact complement hs (by unfold Quad.sum; omega) uc
  · exact complement hs (by unfold Quad.sum; omega) ua
  · exact complement hs (by unfold Quad.sum; omega) ud
  · exact complement hs (by unfold Quad.sum; omega) ub
  · exact complement hs (by unfold Quad.sum; omega) ua
  · exact complement hs (by unfold Quad.sum; omega) uc
  · exact complement hs (by unfold Quad.sum; omega) ub
  · exact complement hs (by unfold Quad.sum; omega) ua

/-- The four component bounds for an exceptional row. -/
theorem floors_spec {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    (floors (reconstructed (pairedProfile (levels n)))).LE (levels n) := by
  have htr := triples_sharp (large hij hj hbad) (by omega : 14 ≤ n)
  have heq {p : ℕ} (h : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
    obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
    unfold low levelAt top
    rw [ninth_eq hij hj hbad h ht hd]
  dsimp only at htr
  rw [heq (p:=2) (by decide), heq (p:=3) (by decide),
    heq (p:=5) (by decide), heq (p:=7) (by decide)] at htr
  have hc := Layers.triple237_of_failure hij hj hbad
  have hs := growth_sum hij hj hbad
  have hp := paired_bounds hij hj hbad
  refine refine_spec hp hp.2.1 (pair25_of_failure hij hj hbad) hp.2.2.2.1
    (pair35_of_failure hij hj hbad) hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
    ⟨?_,?_,?_,seven_floor hij hj hbad⟩
  all_goals
    clear * - htr hc hs
    simp only [Quad.sum, levels, Quad.pack] at hc hs ⊢
    omega

/-- The shared lower bound used in the order redistribution argument. -/
theorem floor_spec {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    let L := floorAt (pairedProfile (levels n))
    (⟨L,L,L,L⟩ : Quad).LE (levels n) := by
  obtain ⟨ha,hb,hc,hd⟩ := floors_spec hij hj hbad
  exact ⟨(min_le_left _ _).trans ((min_le_left _ _).trans ha),
    (min_le_left _ _).trans ((min_le_right _ _).trans hb),
    (min_le_right _ _).trans ((min_le_left _ _).trans hc),
    (min_le_right _ _).trans ((min_le_right _ _).trans hd)⟩

end Erdos699.Peaks.Eight.WindowCaps
