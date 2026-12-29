module

public import Erdos699.ProjectedPowers
public import Erdos699.ReducedSpan
public import Erdos699.EightProfileCount5854
import all Erdos699.EightAbsProfile

/-!
# Applying earlier Padé estimates after removing the common excess

Only upper bounds on pairs and triples enter the projection. They are
preserved by decreasing the levels. In particular the cap on the pair
(2,5) removes the uppermost shifted layer of the first grid axis.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Centered
open Finset Nine ProfileCover ProfileSpeed ProfileSpeed.Refined Stagger

set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

def floorAt (t : Cell) : ℕ :=
  let z := WindowCaps.refineFloors (reconstructed t) ⟨206593,258751,82585,240067⟩
    1561714 1545400 1601243 1490125 1874166 1524433
  min (min z.a z.b) (min z.c z.d)

theorem positive (t : Cell) : 0 < floorAt t := by
  have step {x y z : ℕ} (h : 0 < x) : 0 < max (max x y) z :=
    h.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  exact lt_min (lt_min (step (by decide)) (step (by decide)))
    (lt_min (step (by decide)) (step (by decide)))

theorem bounds {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    light (levels n) ∧
    let L := floorAt (pairedProfile (levels n))
    (⟨L,L,L,L⟩ : Quad).LE (trim (levels n)) := by
  obtain ⟨h23,h25,h27,h35,h37,h57⟩ := ProjectedPowers.pair_of_failure hij hj hbad
  obtain ⟨h235,_,h257,h357⟩ := ProjectedPowers.triple_of_failure hij hj hbad
  have h237 := Layers.triple237_of_failure hij hj hbad
  have hl : light (levels n) := by
    unfold light
    exact ⟨h235.trans (by decide),h237.trans (by decide),
      h257.trans (by decide),h357.trans (by decide)⟩
  have hx := paired_bounds hij hj hbad
  obtain ⟨⟨ha,hb,hc,hd⟩,hp,_,heq⟩ := trim_spec hx hl
  have hs := hp.1
  unfold Quad.sum at hs
  have he := same_cell hp hx heq
  have low : (⟨206593,258751,82585,240067⟩ : Quad).LE (trim (levels n)) := by
    clear * - ha hb hc hd hs h235 h237 h257 h357
    simp only [Quad.LE]
    exact ⟨by omega,by omega,by omega,by omega⟩
  have hv := WindowCaps.refine_spec hp
    ((Nat.add_le_add ha hb).trans h23) ((Nat.add_le_add ha hc).trans h25)
    ((Nat.add_le_add ha hd).trans h27) ((Nat.add_le_add hb hc).trans h35)
    ((Nat.add_le_add hb hd).trans h37) ((Nat.add_le_add hc hd).trans h57) low
  rw [he] at hv
  obtain ⟨ua,ub,uc,ud⟩ := hv
  exact ⟨hl, (min_le_left _ _).trans ((min_le_left _ _).trans ua),
    (min_le_left _ _).trans ((min_le_right _ _).trans ub),
    (min_le_right _ _).trans ((min_le_left _ _).trans uc),
    (min_le_right _ _).trans ((min_le_right _ _).trans ud)⟩

/-- The old frame carries a bound on a pair sum to the grid itself. -/
theorem axis_cap {x : Quad} (hp : pairedBounds x) (hac : x.a+x.c ≤ 1545400) :
    let t := pairedProfile x
    center t.1 t.2.1 t.2.2 ≤ 2026254 := by
  have hv := (frame hp (profile_good hp)).2.1.2
  have hs := hp.1
  omega

def reduced := retained.filter fun t => center t.1 t.2.1 t.2.2 ≤ 2026254

theorem reduced_card : reduced.card = 342 := by decide +kernel

theorem stays_reduced {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    pairedProfile (levels n) ∈ reduced := by
  exact mem_filter.mpr ⟨stays_retained hij hj hbad (tables_of_failure hij hj hbad),
    axis_cap (paired_bounds hij hj hbad) (ProjectedPowers.pair_of_failure hij hj hbad).2.1⟩

end Erdos699.Peaks.Eight.Centered
