module

public import Erdos699.EightSoloPrimeStrongHeavy
public import Erdos699.EightSoloPrimeStrong
public import Erdos699.EightSoloCurveStrongEquality
public import Erdos699.EightSoloGridDoubleRow
public import Erdos699.EightSoloPair

/-!
# Eighteen points of positive relative weight

Only keep marks whose gcd exceeds n to the power 1997/1000000.
At the boundary a single integral quartic recovers even the marks
above the original fixed threshold. A sparse row forces repeated
roots of its restriction to that row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset ShortSpan Quartic025

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000
variable {n j t : ℕ}

theorem eighteen_strong (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) : 18 ≤ strongCount n j :=
  eighteen_strong_of_four hij hj hbad hr (strong_four hij hj hbad hr)

theorem strong_curve (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : strongCount n j ≤ 18) :
    ∃ P : Poly, SmallCurve P n j := by
  obtain ⟨P,hk,hl,hp,hg,_⟩ :=
    strong_eighteen_curve hij hj hbad hr (strong_four hij hj hbad hr) he
  exact ⟨P,hk,hl,hp,hg⟩

theorem strong_singular (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hle : (strongMarks n j t).card ≤ 3) :
    ∃ s ∈ strongMarks n j t, Singular P t s := by
  obtain ⟨s,hm,_,_,hg⟩ := strong_heavy_three hij hj hbad hr ht hle
  exact ⟨s,hm,singular_at P hij hj hbad hr hc (by simp at ht; omega)
    (strong_to_large hij hj hbad t hm)
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 307708 ≤ 328007)).trans hg)⟩

theorem strong_double_row (P : Poly) (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : SmallCurve P n j)
    (ht : t ∈ ({3,4,6,7} : Finset ℕ)) (hle : (strongMarks n j t).card ≤ 2) :
    (∃ s ∈ strongMarks n j t, ∃ u ∈ strongMarks n j t,
      s ≠ u ∧ Singular P t s ∧ Singular P t u) ∨
    ∃ s ∈ strongMarks n j t, TriplePoint P t s := by
  obtain ⟨s,hs,h1⟩ := strong_singular P hij hj hbad hr hc ht (hle.trans (by decide))
  by_cases hpair : ∃ u ∈ strongMarks n j t, s ≠ u ∧ Singular P t u
  · obtain ⟨u,hu,hne,h2⟩ := hpair
    exact Or.inl ⟨s,hs,u,hu,hne,h1,h2⟩
  have ht' : t < 8 := by simp at ht; omega
  have cap : ((strongMarks n j t).erase s).card ≤ 1 := by rw [card_erase_of_mem hs]; omega
  have hu (u : ℕ) (hm : u ∈ (strongMarks n j t).erase s) :
      (Nat.gcd (n-t) (j-u))^1000000 ≤ n^307708 := by
    obtain ⟨hne,hmu⟩ := mem_erase.mp hm
    exact (lt_of_not_ge (fun hg => hpair ⟨u,hmu,hne.symm,
      singular_at P hij hj hbad hr hc ht' (strong_to_large hij hj hbad t hmu) hg⟩)).le
  have hrest := prod_le_prod hu
  rw [prod_const,← pow_mul] at hrest
  have htiny : 307708*((strongMarks n j t).erase s).card ≤ 307708 := by omega
  have hq := strong_product hij hj hbad hr ht
  rw [← prod_pow,← mul_prod_erase _ _ hs] at hq
  refine Or.inr ⟨s,hs,triple_at P hij hj hbad hr hc ht' (strong_to_large hij hj hbad t hs) ?_⟩
  by_contra! h
  apply hq.not_ge
  apply (Nat.mul_le_mul h.le (hrest.trans (Nat.pow_le_pow_right (by omega : 0 < n) htiny))).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Erdos699.Peaks.Eight.Solo
