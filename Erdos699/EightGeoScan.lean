module

public import Erdos699.EightGeoTables
public import Erdos699.EightWideLineFastProof
public import Erdos699.EightWideLineBridge
import Mathlib.Tactic.ClearExcept
public import Erdos699.EightDoubleSound

/-! # Checking decic sections using the moments and saturated graphs -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Wide
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 60000

def early (x y z A B C D : Row) : Bool :=
  decide (x.a+y.a+z.a+A.a+B.a+C.a+D.a ≤ 10) &&
  decide (x.a+y.b+z.c+A.d+B.e+C.g+D.h ≤ 10) &&
  decide (y.b+z.b+A.b+B.b+C.b+D.b ≤ 10) &&
  decide (y.a+z.b+A.c+B.d+C.f+D.g ≤ 10) &&
  decide (z.c+A.c+B.c+C.c+D.c ≤ 10) &&
  decide (z.a+A.b+B.c+C.e+D.f ≤ 10)

private theorem early_ok {w : Grid} (h : passes 10 w = true) :
    early w.r0 w.r1 w.r2 w.r3 w.r4 w.r6 w.r7 = true := by
  simp only [passes,Bool.and_eq_true] at h
  have hf := Grid.fits_iff.mp h.1.1
  have a := hf false 0 (by decide)
  have b := hf true 0 (by decide)
  have c := hf false 1 (by decide)
  have d := hf true 1 (by decide)
  have e := hf false 2 (by decide)
  have f := hf true 2 (by decide)
  simp [Grid.line,Row.ofFun,Row.total,Grid.get,Row.get] at a b c d e f
  simp only [early,Bool.and_eq_true,decide_eq_true_eq]
  omega

def finish (A B C D : Row) : Bool :=
  (positive 0).all fun x =>
  (positive 1).all fun y =>
  (positive 2).all fun z =>
    let m := x.total + y.total + z.total
    decide (9 < m) || !(early x y z A B C D) || ((sections 5 (11-m)).all fun u =>
      !fastPass 10 ⟨x,y,z,A,B,u,C,D⟩)

def scan (A : Row) : Bool :=
  (sections 4 10).all fun B =>
  (sixth (3*B.first-2*A.first)).all fun C =>
  (seventh (512*(4*B.first-3*A.first)+(A.second+2*C.second-2*B.second))).all fun D =>
    decide (D.second+2*B.second ≠ A.second+2*C.second) ||
    decide (A.count+B.count+C.count+D.count < 17) ||
    !(freeFit 10 A B C D) || finish A B C D

theorem reject {w : Grid} (hscan : (sections 3 10).all scan = true)
    (hv : ∀ t < 8, Valid t (w.get t)) (hs : w.Full 10)
    (ho : w.r0.total+w.r1.total+w.r2.total+w.r5.total = 11)
    (hp : 2 ≤ w.r0.a ∧ 2 ≤ w.r0.total ∧ 2 ≤ w.r1.total ∧ 2 ≤ w.r2.total ∧ 2 ≤ w.r5.total)
    (hc : 17 ≤ w.r3.count+w.r4.count+w.r6.count+w.r7.count)
    (hm : w.r6.first+2*w.r3.first = 3*w.r4.first ∧ w.r7.first+3*w.r3.first = 4*w.r4.first ∧
      w.r7.second+2*w.r4.second = w.r3.second+2*w.r6.second)
    (hpass : passes 10 w = true) : False := by
  have hf : FreeBounds 10 w.r3 w.r4 w.r6 w.r7 :=
    Grid.free_bounds hpass (reserve 10) hp.1
  have hfit := (free_fit_of_bounds hf).2.2
  have pa : w.r3 ∈ sections 3 10 := mem_sections (hv 3 (by decide)) (hs 3 (by decide))
  have pb : w.r4 ∈ sections 4 10 := mem_sections (hv 4 (by decide)) (hs 4 (by decide))
  have pc : w.r6 ∈ sixth (3*w.r4.first-2*w.r3.first) := by
    rw [show 3*w.r4.first-2*w.r3.first = w.r6.first by clear * - hm; omega]
    exact mem_sixth (mem_sections (hv 6 (by decide)) (hs 6 (by decide)))
  have pd : w.r7 ∈ seventh
      (512*(4*w.r4.first-3*w.r3.first)+(w.r3.second+2*w.r6.second-2*w.r4.second)) := by
    rw [show 4*w.r4.first-3*w.r3.first = w.r7.first by clear * - hm; omega,
        show w.r3.second+2*w.r6.second-2*w.r4.second = w.r7.second by clear * - hm; omega]
    exact mem_seventh (mem_sections (hv 7 (by decide)) (hs 7 (by decide)))
  have ha := List.all_eq_true.mp hscan _ pa
  rw [scan] at ha
  have hb := List.all_eq_true.mp ha _ pb
  have h₁ := List.all_eq_true.mp hb _ pc
  have h₂ := List.all_eq_true.mp h₁ _ pd
  simp only [decide_eq_false (not_not.mpr hm.2.2),decide_eq_false (not_lt_of_ge hc),
    hfit,Bool.not_true,Bool.false_or] at h₂
  have hx : w.r0 ∈ positive 0 := mem_positive (hv 0 (by decide)) hp.2.1 (by clear * - hp ho; omega)
  have hy : w.r1 ∈ positive 1 := mem_positive (hv 1 (by decide)) hp.2.2.1 (by clear * - hp ho; omega)
  have hz : w.r2 ∈ positive 2 := mem_positive (hv 2 (by decide)) hp.2.2.2.1 (by clear * - hp ho; omega)
  have hu : w.r5 ∈ sections 5 (11-(w.r0.total+w.r1.total+w.r2.total)) :=
    mem_sections (hv 5 (by decide)) (by clear * - ho; omega)
  rw [finish] at h₂
  have h₃ := List.all_eq_true.mp h₂ _ hx
  have h₄ := List.all_eq_true.mp h₃ _ hy
  have h₅ := List.all_eq_true.mp h₄ _ hz
  have hle : ¬ 9 < w.r0.total+w.r1.total+w.r2.total := by clear * - hp ho; omega
  simp only [decide_eq_false hle,early_ok hpass,Bool.not_true,Bool.false_or] at h₅
  have hbad : (!fastPass 10 w) = true := List.all_eq_true.mp h₅ _ hu
  rw [fastPass_of_passes hpass] at hbad
  exact Bool.false_ne_true hbad

end Erdos699.Peaks.Eight.Quint.Geo
