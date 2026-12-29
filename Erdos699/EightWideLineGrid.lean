module

public import Erdos699.EightDoubleRow

/-!
# Checking intersections of saturated sections

A grid stores the required order at each label. For each family of
parallel graphs collect pairs of unscaled values at the four crossings
with each saturated graph. A single common ratio must fit all pairs,
including those at intersections outside the triangle.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false

structure Grid where
  r0 : Row
  r1 : Row
  r2 : Row
  r3 : Row
  r4 : Row
  r5 : Row
  r6 : Row
  r7 : Row

def Grid.get (w : Grid) : ℕ → Row
  | 0 => w.r0
  | 1 => w.r1
  | 2 => w.r2
  | 3 => w.r3
  | 4 => w.r4
  | 5 => w.r5
  | 6 => w.r6
  | _ => w.r7

def Grid.line (w : Grid) (dir : Bool) (i : ℕ) : Row :=
  Row.ofFun fun t => if i ≤ t then (w.get t).get (if dir then t-i else i) else 0

def Grid.fits (w : Grid) (d : ℕ) : Bool :=
  (List.range 8).all fun i =>
    decide ((w.line false i).total ≤ d) && decide ((w.line true i).total ≤ d)

def height (dir : Bool) (i t : ℕ) : ℤ :=
  if dir then (t:ℤ)-i else (i:ℤ)

def Grid.crossings (w : Grid) (d : ℕ) (dir : Bool) (i : ℕ) : List (ℤ × ℤ) :=
  let L := w.line dir i
  if L.total = d then
    [3,4,6,7].map fun t =>
      ((w.get t).value (height dir i t),L.value (t:ℤ))
  else []

def compatible : (ℤ × ℤ) → List (ℤ × ℤ) → Bool
  | _, [] => true
  | p, q :: rest =>
    if p.1 = 0 then compatible q rest
    else decide (p.1*q.2 = p.2*q.1) && compatible p rest

def Grid.aligned (w : Grid) (d : ℕ) (dir : Bool) : Bool :=
  compatible (0,0) ((List.range 8).flatMap (w.crossings d dir))

def passes (d : ℕ) (w : Grid) : Bool :=
  w.fits d && w.aligned d false && w.aligned d true

theorem Grid.fits_iff {w : Grid} {d : ℕ} :
    w.fits d = true ↔ ∀ dir i, i < 8 → (w.line dir i).total ≤ d := by
  simp only [Grid.fits,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h dir i hi
    cases dir
    · exact (h i hi).1
    · exact (h i hi).2
  · exact fun h i hi => ⟨h false i hi,h true i hi⟩

theorem Grid.free_bounds {w : Grid} {d : ℕ} (h : passes d w = true) (q : ℕ) (hp : q ≤ w.r0.a) :
    (∀ i ≤ 3, w.r3.get i + w.r4.get i + w.r6.get i + w.r7.get i +
      (if i = 0 then q else 0) ≤ d) ∧
    (∀ i ≤ 3, w.r3.get (3-i) + w.r4.get (4-i) + w.r6.get (6-i) + w.r7.get (7-i) +
      (if i = 0 then q else 0) ≤ d) := by
  simp only [passes,Bool.and_eq_true] at h
  have hf := Grid.fits_iff.mp h.1.1
  constructor
  · intro i hi
    have hh := hf false i (by omega)
    simp only [Grid.line,Row.ofFun,Row.total,Grid.get,hi,show i ≤ 4 by omega,
      show i ≤ 6 by omega,show i ≤ 7 by omega,ite_true,Bool.false_eq_true,ite_false] at hh
    by_cases hz : i = 0
    · subst i
      simp only [ite_true,le_refl,Row.get] at hh ⊢
      omega
    · rw [ite_eq_right hz]; omega
  · intro i hi
    have hh := hf true i (by omega)
    simp only [Grid.line,Row.ofFun,Row.total,Grid.get,hi,show i ≤ 4 by omega,
      show i ≤ 6 by omega,show i ≤ 7 by omega,ite_true] at hh
    by_cases hz : i = 0
    · subst i
      simp only [ite_true,le_refl,Nat.sub_zero,Row.get] at hh ⊢
      omega
    · rw [ite_eq_right hz]; omega

end Erdos699.Peaks.Eight.Quint.Wide
