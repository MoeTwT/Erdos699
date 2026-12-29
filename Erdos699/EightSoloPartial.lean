module

public import Erdos699.EightSoloMoments
public import Erdos699.EightSoloGridJetPoly
import Mathlib.Tactic.Ring

/-!
# Derivatives from the four split sections

The restrictions at 3, 4, 6, 7 determine the X-polynomial up to a
multiple of (X-3)(X-4)(X-6)(X-7). Its leading coefficient is independent
of Y, so the value at (0,0) fixes it. All interpolation denominators
are cleared by 6048 = 12 * 504.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Quartic025 JointForm.SoloGrid.Contact

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
variable {P : Poly} {A B C D : Roots}

private theorem distribute (k a b c d m x y z w p q r s : ℤ) :
    k * (a*x+b*y+c*z+d*w+m*(168*p-252*q+168*r-72*s)) =
    a*(k*x)+b*(k*y)+c*(k*z)+d*(k*w)+m*(168*(k*p)-252*(k*q)+168*(k*r)-72*(k*s)) := by
  ring

theorem partial1 (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) (h0 : P.val 0 0 = 0) (s : ℕ) :
    P.k * test1 A B C D s = 6048 * P.val 1 s := by
  have h := distribute P.k (45360) (-60480) (36288) (-15120) (-180)
    (A.eval s) (B.eval s) (C.eval s) (D.eval s) (A.eval 0) (B.eval 0) (C.eval 0) (D.eval 0)
  rw [← ha,← hb,← hc,← hd,← ha,← hb,← hc,← hd] at h
  have he : P.e = 0 := by simpa [Poly.val] using h0
  unfold test1 correction
  refine Eq.trans (by ring : _ = P.k * ((45360)*A.eval s+(-60480)*B.eval s+
    (36288)*C.eval s+(-15120)*D.eval s+(-180)*(168*A.eval 0-252*B.eval 0+168*C.eval 0-72*D.eval 0))) ?_
  refine h.trans ?_
  simp only [Poly.val,he]
  ring

theorem partial3 (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) (h0 : P.val 0 0 = 0) (s : ℕ) :
    P.k * test3 A B C D s = 6048 * (translate P 3 s).d := by
  have h := distribute P.k (-9576) (12096) (-4032) (1512) (12)
    (A.eval s) (B.eval s) (C.eval s) (D.eval s) (A.eval 0) (B.eval 0) (C.eval 0) (D.eval 0)
  rw [← ha,← hb,← hc,← hd,← ha,← hb,← hc,← hd] at h
  have he : P.e = 0 := by simpa [Poly.val] using h0
  unfold test3 correction
  refine Eq.trans (by ring : _ = P.k * ((-9576)*A.eval s+(12096)*B.eval s+
    (-4032)*C.eval s+(1512)*D.eval s+(12)*(168*A.eval 0-252*B.eval 0+168*C.eval 0-72*D.eval 0))) ?_
  refine h.trans ?_
  simp only [Poly.val,translate,he]
  ring

theorem partial4 (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) (h0 : P.val 0 0 = 0) (s : ℕ) :
    P.k * test4 A B C D s = 6048 * (translate P 4 s).d := by
  have h := distribute P.k (-3024) (1008) (3024) (-1008) (-6)
    (A.eval s) (B.eval s) (C.eval s) (D.eval s) (A.eval 0) (B.eval 0) (C.eval 0) (D.eval 0)
  rw [← ha,← hb,← hc,← hd,← ha,← hb,← hc,← hd] at h
  have he : P.e = 0 := by simpa [Poly.val] using h0
  unfold test4 correction
  refine Eq.trans (by ring : _ = P.k * ((-3024)*A.eval s+(1008)*B.eval s+
    (3024)*C.eval s+(-1008)*D.eval s+(-6)*(168*A.eval 0-252*B.eval 0+168*C.eval 0-72*D.eval 0))) ?_
  refine h.trans ?_
  simp only [Poly.val,translate,he]
  ring

theorem partial6 (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) (h0 : P.val 0 0 = 0) (s : ℕ) :
    P.k * test6 A B C D s = 6048 * (translate P 6 s).d := by
  have h := distribute P.k (1008) (-3024) (-1008) (3024) (6)
    (A.eval s) (B.eval s) (C.eval s) (D.eval s) (A.eval 0) (B.eval 0) (C.eval 0) (D.eval 0)
  rw [← ha,← hb,← hc,← hd,← ha,← hb,← hc,← hd] at h
  have he : P.e = 0 := by simpa [Poly.val] using h0
  unfold test6 correction
  refine Eq.trans (by ring : _ = P.k * ((1008)*A.eval s+(-3024)*B.eval s+
    (-1008)*C.eval s+(3024)*D.eval s+(6)*(168*A.eval 0-252*B.eval 0+168*C.eval 0-72*D.eval 0))) ?_
  refine h.trans ?_
  simp only [Poly.val,translate,he]
  ring

theorem partial7 (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) (h0 : P.val 0 0 = 0) (s : ℕ) :
    P.k * test7 A B C D s = 6048 * (translate P 7 s).d := by
  have h := distribute P.k (-1512) (4032) (-12096) (9576) (-12)
    (A.eval s) (B.eval s) (C.eval s) (D.eval s) (A.eval 0) (B.eval 0) (C.eval 0) (D.eval 0)
  rw [← ha,← hb,← hc,← hd,← ha,← hb,← hc,← hd] at h
  have he : P.e = 0 := by simpa [Poly.val] using h0
  unfold test7 correction
  refine Eq.trans (by ring : _ = P.k * ((-1512)*A.eval s+(4032)*B.eval s+
    (-12096)*C.eval s+(9576)*D.eval s+(-12)*(168*A.eval 0-252*B.eval 0+168*C.eval 0-72*D.eval 0))) ?_
  refine h.trans ?_
  simp only [Poly.val,translate,he]
  ring

theorem partialXY (ha : SectionAt P 3 A) (hb : SectionAt P 4 B)
    (hc : SectionAt P 6 C) (hd : SectionAt P 7 D) (s : ℕ) :
    P.k * testXY A B C D s = 6048 * (translate P 3 s).x := by
  have h : P.k * testXY A B C D s =
      -9576*(P.k*A.dy s)+12096*(P.k*B.dy s)-4032*(P.k*C.dy s)+1512*(P.k*D.dy s) := by
    unfold testXY
    ring
  rw [h,← ha.dy,← hb.dy,← hc.dy,← hd.dy]
  simp only [alongY,translate]
  ring

end Erdos699.Peaks.Eight.Solo
