module

public import Erdos699.Middle
public import Erdos699.SevenJet013
public import Erdos699.SevenJet031
public import Erdos699.SevenJetCaps013
public import Erdos699.SevenJet103
public import Erdos699.SevenJet130
public import Erdos699.SevenJetCaps103
public import Erdos699.SevenWeightBound

/-!
# Six exclusions for ordered triples in the seventh column

Three of the four products use the diagonal factor. Its nonvanishing
follows from the theorem for the two central choices of j.
-/

@[expose] public section
namespace Erdos699.Seven
open Peaks Peaks.Slots Finset

set_option exponentiation.threshold 1000000

private theorem three_terms (n : ℕ) (pos m : ℕ → ℕ) :
    (∑ p ∈ indices 7, m (pos p) * Ten.level n 7 p) =
      m (pos 2) * Ten.level n 7 2 + m (pos 3) * Ten.level n 7 3 +
      m (pos 5) * Ten.level n 7 5 := by
  rw [show indices 7 = {2,3,5} by decide +kernel]
  simp [add_assoc]

theorem ordered_exclusions {n j : ℕ} (hn : 2^524288 ≤ n) (hij : 7 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 7) (hd : ∀ p, top n 7 p ∣ n-pos p) :
    (pos 2,pos 3,pos 5) ≠ (3,1,0) ∧ (pos 2,pos 3,pos 5) ≠ (3,0,1) ∧
      (pos 2,pos 3,pos 5) ≠ (1,3,0) ∧ (pos 2,pos 3,pos 5) ≠ (1,0,3) ∧
      (pos 2,pos 3,pos 5) ≠ (0,3,1) ∧ (pos 2,pos 3,pos 5) ≠ (0,1,3) := by
  have hsep : j < n-j := by
    by_contra! h
    exact hbad (near_middle (by decide) hij hj (by omega))
  have h130 :
      95976 ≤ m130 (pos 2) * Ten.level n 7 2 + m130 (pos 3) * Ten.level n 7 3 +
        m130 (pos 5) * Ten.level n 7 5 := by
    obtain ⟨F,hF,hb,hv⟩ := poly130 hij hj hbad hsep
    have hl := weight_bound_wide (M:=98) (m:=m130) hn (by decide +kernel)
      (by decide) hF hb (by decide) hv ht hd
    rw [three_terms] at hl
    omega
  simp only [Ne, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨h2,h3,h5⟩
    have hl := h130
    rw [h2,h3,h5] at hl
    exact (not_le_of_gt (show 95975 < 95976 by decide)) (hl.trans (cap310 hn))
  · rintro ⟨h2,h3,h5⟩
    have hl := h130
    rw [h2,h3,h5] at hl
    exact (not_le_of_gt (show 95975 < 95976 by decide)) (hl.trans (cap301 hn))
  · rintro ⟨h2,h3,h5⟩
    have hl := h130
    rw [h2,h3,h5] at hl
    exact (not_le_of_gt (show 95975 < 95976 by decide)) (hl.trans (cap130 hn))
  · rintro ⟨h2,h3,h5⟩
    obtain ⟨F,hF,hb,hv⟩ := poly103 hij hj hbad hsep
    have hl := weight_bound_wide (M:=95) (m:=m103) hn (by decide +kernel)
      (by decide) hF hb (by decide) hv ht hd
    rw [three_terms, h2,h3,h5, show m103 1 = 15 by rfl, show m103 0 = 22 by rfl,
      show m103 3 = 11 by rfl] at hl
    have := cap103 hn
    omega
  · rintro ⟨h2,h3,h5⟩
    obtain ⟨F,hF,hb,hv⟩ := poly031 hij hj hbad hsep
    have hl := weight_bound_wide (M:=128) (m:=m031) hn (by decide +kernel)
      (by decide) hF hb (by decide) hv ht hd
    rw [three_terms, h2,h3,h5, show m031 0 = 27 by rfl, show m031 3 = 14 by rfl,
      show m031 1 = 22 by rfl] at hl
    have := cap031 hn
    omega
  · rintro ⟨h2,h3,h5⟩
    obtain ⟨F,hF,hb,hv⟩ := poly013 hij hj hbad
    have hl := weight_bound_wide (M:=162) (m:=m013) hn (by decide +kernel)
      (by decide) hF hb (by decide) hv ht hd
    rw [three_terms, h2,h3,h5, show m013 0 = 32 by rfl, show m013 1 = 27 by rfl,
      show m013 3 = 18 by rfl] at hl
    have := cap013 hn
    omega

end Erdos699.Seven
