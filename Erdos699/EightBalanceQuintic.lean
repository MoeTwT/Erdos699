module

public import Erdos699.EightBalanceThird
public import Erdos699.EightFullQuint
import all Erdos699.EightQuintElim

/-!
# Quintic interpolation for an arbitrary number of strong marks

Use the earlier exclusions for fourteen through seventeen free marks.
Starting at eighteen, add the third anchor supplied by row two.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset MvPolynomial Solo ShortSpan

set_option Elab.async false
set_option maxHeartbeats 1800000

variable {n j : ℕ}
variable (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3))
include hij hj hbad hr

private theorem no_cover {F : Biv} (ha : Prime F) (he : F.totalDegree = 5)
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
  obtain ⟨h6,h7,hp⟩ := root_moments he.le hk fa fb fc fd
  have yes := passes_sections ha he hk hu1 h0 h1 fa fb fc fd hA hB hC hD
  by_cases h : 18 ≤ A.count+B.count+C.count+D.count
  · obtain ⟨v,hv⟩ := card_pos.mp (strong_one hij hj hbad hr (by decide : 2 < 8))
    have hv2 := Quartic025.mark_le hij hj hbad (by decide) (mem_filter.mp hv).1
    have h2 : eval ![2,(v:ℤ)] F = 0 := hz 2 (by decide) v hv
    exact large_sections sa sb sc sd hu1 hv2 h h6 h7 hp yes
      (third_anchor he.le hk fa fb fc fd h0 h1 h2 hA)
  have hlo : 14 ≤ A.count+B.count+C.count+D.count := by
    rw [ca,cb,cc,cd]
    simpa [sum_insert,add_assoc] using fourteen_free hij hj hbad hr
  have no : FiveScan.passes A B C D u = false := by
    rcases (show A.count+B.count+C.count+D.count ≤ 17 by omega).eq_or_lt with ht|ht
    · exact FiveScan.impossible17 sa sb sc sd hu1 ht h6 h7 hp
    · exact FiveScan.impossible sa sb sc sd hu1 hlo (Nat.le_of_lt_succ ht) h6 h7 hp
  rw [yes] at no
  contradiction

/-- On any of the three placements no nonzero quintic, of any height,
can vanish on every strong mark. -/
theorem quintic_zero {P : Biv} (hp : P.totalDegree ≤ 5) (hz : covers n j P) : P = 0 := by
  by_contra hne
  obtain ⟨F,hf,sf,hz'⟩ := shrink_quintic (points n j) (point_bounds hij hj hbad) hne hp
    (fun p hm => hz p.1 (mem_points.mp hm).1 p.2 (mem_points.mp hm).2)
  have hF : covers n j F := fun t ht s hs => hz' (t,s) (mem_points.mpr ⟨ht,hs⟩)
  have h0 := forced_zero hij hj hbad sf hF
  obtain ⟨A,ha,hd,heq⟩ := factor_large hf sf h0 (no_four hij hj hbad hr)
  obtain ⟨c,hc,hfc⟩ := scalar_multiple hf sf hd heq
  have root (p : Fin 2 → ℤ) (h : eval p F = 0) : eval p A = 0 := by
    rw [hfc,map_mul,eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  refine no_cover hij hj hbad hr ha heq ⟨heq.le,?_⟩ (root _ h0)
    (fun t ht s hs => root _ (hF t ht s hs))
  intro d
  have hb := sf.2 d
  rw [hfc,coeff_C_mul,Int.natAbs_mul] at hb
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)).trans hb

end Erdos699.Peaks.Eight.Quint.Balance
