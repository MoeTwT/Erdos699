module

public import Erdos699.CubicU1304Rep
import all Erdos699.CubicU1304Rep
import all Erdos699.CubicRepresentatives

/-!
# A monic representative of discriminant 1384

One shortest direction is monic already. The other has leading
coefficient of absolute value two and reduces to the same cubic after
a signed exchange of coordinates.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Binary

private theorem pairs1384 : shortPairs 1384 = [(31,1),(34,2)] := by decide +kernel

theorem rep1384 {f : Binary} (hf : f.Valid) (hd : f.disc=1384) :
    ∃ x y : ℤ, x^3-5*x^2*y-2*x*y^2+2*y^3=f.d ∧ 31*x^2-8*x*y+34*y^2=f.C := by
  obtain ⟨g,x,y,hg,heq,hH,ht⟩ := reducedPairs (e:=1384) hf hd (by decide) (by decide)
  rw [pairs1384] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
  rcases ht with h|h
  · let r : Binary := ⟨1,-5,-2,2⟩
    have ha : g.a^2=1 := by
      rcases (show g.a=1 ∨ g.a= -1 by omega) with h|h <;> rw [h] <;> decide
    have hA : g.A=r.A := (show g.A=31 by omega).trans (by unfold r; decide)
    have hP := signP (show g.disc=r.disc from hg.trans (by unfold r; decide))
      (show g.a^2=r.a^2 by exact ha) hA
    obtain ⟨u,v,_,h1,h2⟩ := transport r hf heq hH ha rfl hA hP
    refine ⟨u,v,?_,?_⟩
    · rw [← h1]
      simp only [r,eval]
      ring
    rw [← h2]
    simp only [r,H,A,B,C]
    ring
  · let r : Binary := ⟨2,2,-5,-1⟩
    have ha : g.a^2=4 := by
      rcases (show g.a=2 ∨ g.a= -2 by omega) with h|h <;> rw [h] <;> decide
    obtain ⟨u,v,h1,h2⟩ := transportTwo r x y ha rfl (hg.trans (by unfold r; decide))
      ((show g.A=34 by omega).trans (by unfold r; decide))
    refine ⟨-v,u,?_,?_⟩
    · rw [← heq,← h1]
      simp only [r,eval]
      ring
    rw [← hH,← h2]
    simp only [r,H,A,B,C]
    ring

end Erdos699I3.Hessian.Binary
