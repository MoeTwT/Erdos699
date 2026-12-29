module

public import Erdos699.Eight025Kept
public import Erdos699.Eight025Selection
public import Erdos699.Eight025Extensions
public import Erdos699.EightLineCoverSmall

/-!
# A finite obstruction to having only thirteen marks on the free rows

A counterexample with only thirteen marks on the free rows would give
a seventeen-point configuration outside the explicit list, regardless
of how many marks the other rows carry. Exhaustiveness of the list
remains a separate question.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open ShortSpan Finset LineCover

set_option Elab.async false
set_option maxHeartbeats 1400000

def rowPoints (t : ℕ) (u : Finset ℕ) : List (ℕ × ℕ) :=
  ((List.range (t+1)).filter fun s => decide (s ∈ u)).map fun s => (t,s)

def freeRows (T : ℕ → Finset ℕ) : List (ℕ × ℕ) :=
  rowPoints 3 (T 3) ++ rowPoints 4 (T 4) ++ rowPoints 6 (T 6) ++ rowPoints 7 (T 7)

def Singles (T : ℕ → Finset ℕ) : Prop :=
  ∀ u ∈ ({0,1,2,5} : Finset ℕ), (T u).card = 1

def Listed (T : ℕ → Finset ℕ) : Prop :=
  ∃ R ∈ givenSupports, freePart R = freeRows T ∧
    ∀ t : ℕ, t < 8 → ∀ s ∈ T t, (t,s) ∈ R

theorem Configuration.covered_of_listed {S : ℕ → Finset ℕ} (h : Configuration S)
    (hall : ∀ T, Configuration T → Singles T → freeRows T = freeRows S → Listed T) :
    Covered S := by
  let c := chooseCover (freeRows S)
  have hitc (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s ∈ S t) :
      c.check = true ∧ (t,s) ∈ c.points := by
    obtain ⟨T,hT,hf,hsing,hsT⟩ := h.select ht hs
    have eq : freeRows T = freeRows S := by
      rw [freeRows, freeRows, hf 3 (by decide), hf 4 (by decide),
        hf 6 (by decide), hf 7 (by decide)]
    obtain ⟨R,hR,he,hr⟩ := hall T hT hsing eq
    have hc := chosen_cover hR
    rw [he,eq] at hc
    exact ⟨hc.1,hc.2 _ (hr t ht s hsT)⟩
  obtain ⟨s,hs⟩ := h.nonempty 0 (by decide)
  have hc := (hitc 0 (by decide) s hs).1
  simp only [Certificate.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact ⟨c.mult,c.lines,hc.1.1.1,hc.1.1.2,hc.1.2,fun t ht u hu =>
    hc.2 (t,u) (hitc t ht u hu).2⟩

theorem kept_uncovered {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ¬Covered (kept n j) := by
  rintro ⟨m,L,hm,hlen,hl,hc⟩
  exact impossible_small hij hj hbad hm hlen hl (by decide : 145 ≤ 199750)
    (fun t ht s hs hg => hc t ht s (mem_filter.mpr ⟨hs,Or.inr hg⟩))

theorem unlisted_of_thirteen {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (he : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) :
    ∃ T, Configuration T ∧ Singles T ∧ freeRows T = freeRows (kept n j) ∧ ¬Listed T := by
  have hc := configuration_of_thirteen hij hj hbad hr he
  by_contra h
  apply kept_uncovered hij hj hbad
  apply hc.covered_of_listed
  intro T hT hs hf
  by_contra hno
  exact h ⟨T,hT,hs,hf,hno⟩

theorem fourteen_or_unlisted {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) :
    14 ≤ (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card ∨
    ∃ T, Configuration T ∧ Singles T ∧ freeRows T = freeRows (kept n j) ∧ ¬Listed T := by
  have h := thirteen_free hij hj hbad hr
  rcases h.eq_or_lt with he|hl
  · exact Or.inr (unlisted_of_thirteen hij hj hbad hr he.symm)
  exact Or.inl hl

end Erdos699.Peaks.Eight.Quartic025
