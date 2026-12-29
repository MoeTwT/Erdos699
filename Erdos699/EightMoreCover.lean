module

public import Erdos699.EightFiveMatch
public import Erdos699.EightFiveSection
public import Erdos699.EightFiveSearch
public import Erdos699.EightMoreSearch
public import Erdos699.EightSoloNoQuartic

/-!
# No small prime quintic through at most twenty-one strong marks

Each occupied row contributes at least one mark, so at most seventeen
remain on the four free rows. The lower bound of fourteen still holds.
The original scan handles fourteen through sixteen and the new one
handles seventeen.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial ShortSpan
open Solo (strongMarks strongCount strong_one strong_split fourteen_free)

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem no_cover_twenty_one {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hcount : strongCount n j ≤ 21)
    {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
    (sf : Small F) (hF : eval ![(n:ℤ),(j:ℤ)] F = 0) (hz : covers n j F) : False := by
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
  have hcnt : 14 ≤ A.count+B.count+C.count+D.count ∧ A.count+B.count+C.count+D.count ≤ 17 := by
    rw [ca,cb,cc,cd]
    have h4 : 4 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), (strongMarks n j t).card := by
      apply le_trans (b:=∑ _t ∈ ({0,1,2,5} : Finset ℕ), 1) (by decide +kernel)
      exact sum_le_sum fun t ht => strong_one hij hj hbad hr (by simp at ht; omega)
    rw [strong_split] at hcount
    have hi : (∑ t ∈ ({3,4,6,7} : Finset ℕ), (strongMarks n j t).card) ≤ 17 := by omega
    simpa [sum_insert,add_assoc] using And.intro (fourteen_free hij hj hbad hr) hi
  obtain ⟨h6,h7,hp⟩ := root_moments he.le hk fa fb fc fd
  have yes := passes_sections ha he hk hu1 h0 h1 fa fb fc fd hA hB hC hD
  have no : FiveScan.passes A B C D u = false := by
    rcases hcnt.2.eq_or_lt with h|h
    · exact FiveScan.impossible17 sa sb sc sd hu1 h h6 h7 hp
    · exact FiveScan.impossible sa sb sc sd hu1 hcnt.1 (Nat.le_of_lt_succ h) h6 h7 hp
  rw [yes] at no
  contradiction

end Erdos699.Peaks.Eight.Quint
