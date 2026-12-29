module

public import Erdos699.Eight025Reduced
public import Erdos699.Eight025FreeCurve
public import Erdos699.Eight025FreeShape

/-! # A configuration from thirteen marks on the free rows -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open ShortSpan Finset

set_option Elab.async false
set_option maxHeartbeats 900000

theorem configuration_of_thirteen {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
    (he : (marks n j 3).card + (marks n j 4).card + (marks n j 6).card +
      (marks n j 7).card = 13) : Configuration (kept n j) := by
  obtain ⟨P,hk,hb,hp,hf,hg⟩ := free_curve hij hj hbad hr he
  have grid (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s ∈ kept n j t) : s ≤ t :=
    mark_le hij hj hbad ht (mem_filter.mp hs).1
  have hz (t : ℕ) (ht : t < 8) (s : ℕ) (hs : s ∈ kept n j t) : P.val t s = 0 := by
    rcases (mem_filter.mp hs).2 with ha|ha
    · exact hf t ha s (mem_filter.mp hs).1
    exact hg t ht s (grid t ht s hs) ha
  refine ⟨grid,?_,?_,?_,P.short_of_roots hij hj hbad hr hk hb hp hz,⟨P,hk,hz⟩⟩
  · intro t ht
    obtain ⟨s,hs,_,hg'⟩ := visible_mark145 hij hj hbad hr ht
    exact ⟨s,mem_filter.mpr ⟨hs,Or.inr hg'⟩⟩
  · intro t ht
    rw [kept_free ht]
    exact free_shape hij hj hbad hr he t ht
  · rw [kept_free (t:=3) (by decide), kept_free (t:=4) (by decide),
      kept_free (t:=6) (by decide), kept_free (t:=7) (by decide)]
    exact he

end Erdos699.Peaks.Eight.Quartic025
