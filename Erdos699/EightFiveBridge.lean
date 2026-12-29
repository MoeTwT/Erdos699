module

public import Erdos699.EightFiveMatch
public import Erdos699.EightFiveSection
public import Erdos699.EightSoloNoQuartic

/-!
# Twenty strong marks would produce a passing tuple

All three placements have the same four free rows. A strong mark on
each of the other four rows leaves at most sixteen distinct free labels.
The origin and the mark on row one determine the two interpolation
conditions used in the finite test.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial ShortSpan
open Solo (strongMarks strongCount strong_one strong_split fourteen_free)

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j : ℕ}

private theorem free_count (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (heq : strongCount n j = 20) :
    let m := (strongMarks n j 3).card + (strongMarks n j 4).card +
      (strongMarks n j 6).card + (strongMarks n j 7).card
    14 ≤ m ∧ m ≤ 16 := by
  have hlo := fourteen_free hij hj hbad hr
  have h4 : 4 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), (strongMarks n j t).card := by
    apply le_trans (b:=∑ _t ∈ ({0,1,2,5} : Finset ℕ), 1) (by decide +kernel)
    exact sum_le_sum fun t ht => strong_one hij hj hbad hr (by simp at ht; omega)
  rw [strong_split] at heq
  have hhi : (∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card) ≤ 16 := by omega
  simpa [sum_insert,add_assoc] using And.intro hlo hhi

theorem candidate_sections (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (heq : strongCount n j = 20) :
    ∃ (A B C D : Roots) (u : ℕ), A.sorted 3 ∧ B.sorted 4 ∧ C.sorted 6 ∧ D.sorted 7 ∧
      u ≤ 1 ∧ 14 ≤ A.count+B.count+C.count+D.count ∧ A.count+B.count+C.count+D.count ≤ 16 ∧
      C.total+2*A.total = 3*B.total ∧ D.total+3*A.total = 4*B.total ∧
      D.pair+2*B.pair = A.pair+2*C.pair ∧ FiveScan.passes A B C D u = true := by
  obtain ⟨F,ha,he,sf,hz,hF,_⟩ := unique_twenty hij hj hbad hr heq
  have h0 : eval ![0,0] F = 0 := by
    obtain ⟨s,hs⟩ := card_pos.mp (strong_one hij hj hbad hr (by decide : 0 < 8))
    have hs0 := Nat.eq_zero_of_le_zero (Quartic025.mark_le hij hj hbad (by decide)
      (mem_filter.mp hs).1)
    subst s
    exact hz 0 (by decide) 0 hs
  obtain ⟨u,hu⟩ := card_pos.mp (strong_one hij hj hbad hr (by decide : 1 < 8))
  have hu1 := Quartic025.mark_le hij hj hbad (by decide) (mem_filter.mp hu).1
  have h1 : eval ![1,(u:ℤ)] F = 0 := hz 1 (by decide) u hu
  have row (t : ℕ) (ht : t ∈ ({3,4,6,7} : Finset ℕ)) :=
    free_section hij hj hbad hr ha he sf hF hz ht
  obtain ⟨hk,A,sa,ca,fa,hA⟩ := row 3 (by decide)
  obtain ⟨_,B,sb,cb,fb,hB⟩ := row 4 (by decide)
  obtain ⟨_,C,sc,cc,fc,hC⟩ := row 6 (by decide)
  obtain ⟨_,D,sd,cd,fd,hD⟩ := row 7 (by decide)
  have hcnt := free_count hij hj hbad hr heq
  dsimp only at hcnt
  rw [← ca,← cb,← cc,← cd] at hcnt
  obtain ⟨h6,h7,hp⟩ := root_moments he.le hk fa fb fc fd
  exact ⟨A,B,C,D,u,sa,sb,sc,sd,hu1,hcnt.1,hcnt.2,h6,h7,hp,
    passes_sections ha he hk hu1 h0 h1 fa fb fc fd hA hB hC hD⟩

end Erdos699.Peaks.Eight.Quint
