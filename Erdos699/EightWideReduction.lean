module

public import Erdos699.EightMultiSection
public import Erdos699.EightDoubleOrient
public import Erdos699.EightMoreFastProof
public import Erdos699.EightMoreRapidProof
public import Erdos699.EightWideTest6
public import Erdos699.EightWideNine

/-!
# From an arbitrary counterexample to the remaining oriented grids

The exponent of n enters the contact estimates only. All four section
checks are independent of n and j.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset Multi ShortSpan
open Solo (strongCount)

set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

variable {d n j : ℕ} {w : Grid}

theorem Candidate.test (h : Candidate d w) (hfront : front w.r3 = true)
    {p : FinalTest} (hscan : ((freeRows 3 d).filter front).all
      (scanOne (lookupSix d) (lookupSeven d) d p) = true) : p w.r3 w.r4 w.r6 w.r7 = true := by
  have ha : w.r3 ∈ (freeRows 3 d).filter front :=
    List.mem_filter.mpr ⟨mem_freeRows (by decide) (h.free 3 (by decide)),hfront⟩
  exact apply_scanOne (List.all_eq_true.mp hscan _ ha)
    (h.free 4 (by decide)) (mem_lookupSix (h.free 6 (by decide)))
    (mem_lookupSeven (h.free 7 (by decide))) h.counts.1 h.counts.2 h.moments h.bounds h.pattern

theorem Candidate.reject (h : Candidate d w)
    (hchk : fastOccupied d w.r3 w.r4 w.r6 w.r7 = true) : False :=
  apply_fastOccupied (w:=w) hchk h.shape h.full h.occupied
    (h.pos 0 (by decide)) (h.pos 1 (by decide)) (h.pos 2 (by decide)) (h.pos 5 (by decide))
    h.seven h.eight h.totalCount h.pass

theorem no_six (h : Candidate 6 w) (hf : front w.r3 = true) : False :=
  h.reject (h.test hf (p:=fastOccupied 6) checked6)

theorem no_nine (h : Candidate 9 w) : False := by
  have hx : occupied 9 w.r3 w.r4 w.r6 w.r7 = true :=
    apply_scan (p:=occupied 9) (d:=9) nine_checked (h.free 3 (by decide))
      (h.free 4 (by decide)) (h.free 6 (by decide)) (h.free 7 (by decide))
      h.counts.1 h.counts.2 h.moments h.bounds h.pattern
  exact apply_occupied (w:=w) hx h.shape h.occupied (h.pos 0 (by decide)) (h.pos 1 (by decide))
    (h.pos 2 (by decide)) (h.pos 5 (by decide)) h.seven h.eight h.totalCount h.pass

theorem remaining (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j ≤ 21) :
    ∃ v : Grid, front v.r3 = true ∧ (Candidate 7 v ∨ Candidate 8 v) := by
  obtain ⟨F,μ,c⟩ := curve_exists hij hj hbad hr hcount
  obtain ⟨u,hu⟩ := data_exists hij hj hbad hr c
  have hc : Candidate F.totalDegree u :=
    ⟨hu.shape,hu.occupied,hu.pos,hu.seven,hu.eight,total_count hu hcount,
      fun _ ht => allowed_free hij hj hbad hr c hu hcount ht,
      counts hij hj hbad hr hu hcount,
      Grid.free_moments c.prime rfl ((by decide : 2 ≤ 6).trans c.lo) hu.jets hu.full,
      pattern hij hj hbad c hu hcount,
      Grid.passes_true c.prime rfl ((by decide : 2 ≤ 6).trans c.lo) hu.jets hu.full⟩
  obtain ⟨v,hv,hf⟩ := hc.orient
  refine ⟨v,hf,?_⟩
  have lo := c.lo
  have hi := c.hi
  rcases (show F.totalDegree = 6 ∨ F.totalDegree = 7 ∨ F.totalDegree = 8 ∨ F.totalDegree = 9
      by omega) with h|h|h|h <;> rw [h] at hv
  · exact (no_six hv hf).elim
  · exact Or.inl hv
  · exact Or.inr hv
  · exact (no_nine hv).elim

end Erdos699.Peaks.Eight.Quint.Wide
