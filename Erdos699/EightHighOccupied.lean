module

public import Erdos699.EightHighAssign
import all Erdos699.EightMoreFastProof

/-! # Testing the four occupied rows against the free sections

The occupied totals are fixed. Each horizontal or diagonal section bounds
the remaining capacity at the next point. At the last row both the support
and the total excess are tested.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine
set_option Elab.async false
set_option maxHeartbeats 1600000

def check5 (d : ℕ) (v : Quad) (w : Grid) : Bool :=
  let u := directCap d w 5
  let n := v.a
  decide (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 < n) ||
  each (min (u 0) n) fun a =>
  each (min (u 1) (n-a)) fun b =>
  each (min (u 2) (n-a-b)) fun c =>
  each (min (u 3) (n-a-b-c)) fun x =>
  each (min (u 4) (n-a-b-c-x)) fun y =>
    let z := n-a-b-c-x-y
    let W := {w with r5 := put5 a b c x y z}
    decide (u 5 < z) || decide (24 < foldGrid Row.count W) ||
      decide (small d v < foldGrid (load (threshold d)) W)

def check2 (d : ℕ) (v : Quad) (w : Grid) : Bool :=
  let u := directCap d w 2
  each (min (u 0) v.d) fun a =>
  each (min (u 1) (v.d-a)) fun b =>
    let c := v.d-a-b
    decide (u 2 < c) || check5 d v {w with r2 := put2 a b c}

def check1 (d : ℕ) (v : Quad) (w : Grid) : Bool :=
  let u := directCap d w 1
  each (min (u 0) v.b) fun a =>
    let b := v.b-a
    decide (u 1 < b) || check2 d v {w with r1 := put1 a b}

def checkOcc (d : ℕ) (v : Quad) (A B C D : Row) : Bool :=
  let w : Grid := ⟨blank,blank,blank,A,B,blank,C,D⟩
  decide (directCap d w 0 0 < v.c) || check1 d v {w with r0 := put0 v.c}

variable {d : ℕ} {v : Quad} {w : Grid} (cfg : Config d v w)
include cfg

private theorem last (h : check5 d v (part5 w) = true) : False := by
  have hs := shape5 (r:=w.r5) (cfg.shape 5 (by decide))
  have he : w.r5.total = w.r5.a+w.r5.b+w.r5.c+w.r5.d+w.r5.e+w.r5.f :=
    congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.2.2 cfg.pass
  have ha : w.r5.a ≤ directCap d (part5 w) 5 0 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 0 (by decide)
  have hb : w.r5.b ≤ directCap d (part5 w) 5 1 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 1 (by decide)
  have hc' : w.r5.c ≤ directCap d (part5 w) 5 2 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 2 (by decide)
  have hd : w.r5.d ≤ directCap d (part5 w) 5 3 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 3 (by decide)
  have he' : w.r5.e ≤ directCap d (part5 w) 5 4 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 4 (by decide)
  have hf : w.r5.f ≤ directCap d (part5 w) 5 5 := by
    rw [direct5 _ _ _ (by decide)]
    exact hcap 5 (by decide)
  unfold check5 at h
  dsimp only at h
  have hv : v.a = w.r5.total := (cfg.rows 5 (by decide)).symm
  rw [hv] at h
  have h := skip_false h (by omega)
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  have h := each_true h (le_min hc' (by omega))
  have h := each_true h (le_min hd (by omega))
  have h := each_true h (le_min he' (by omega))
  rw [show w.r5.total-w.r5.a-w.r5.b-w.r5.c-w.r5.d-w.r5.e = w.r5.f by omega, hs] at h
  have heq : {part5 w with r5 := w.r5} = w := rfl
  simp only [heq,not_lt.mpr hf,not_lt.mpr cfg.count,not_lt.mpr cfg.energy,decide_false,
    Bool.false_or] at h
  contradiction

private theorem row2 (h : check2 d v (part2 w) = true) : False := by
  have hs := shape2 (r:=w.r2) (cfg.shape 2 (by decide))
  have he : w.r2.total = w.r2.a+w.r2.b+w.r2.c := congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.2.1 cfg.pass
  have ha : w.r2.a ≤ directCap d (part2 w) 2 0 := by
    rw [direct2 _ _ _ (by decide)]
    exact hcap 0 (by decide)
  have hb : w.r2.b ≤ directCap d (part2 w) 2 1 := by
    rw [direct2 _ _ _ (by decide)]
    exact hcap 1 (by decide)
  have hc' : w.r2.c ≤ directCap d (part2 w) 2 2 := by
    rw [direct2 _ _ _ (by decide)]
    exact hcap 2 (by decide)
  have hv : v.d = w.r2.total := (cfg.rows 2 (by decide)).symm
  unfold check2 at h
  dsimp only at h
  rw [hv] at h
  have h := each_true h (le_min ha (by omega))
  have h := each_true h (le_min hb (by omega))
  rw [show w.r2.total-w.r2.a-w.r2.b = w.r2.c by omega,hs] at h
  exact last cfg (skip_false h (not_lt.mpr hc'))

private theorem row1 (h : check1 d v (part1 w) = true) : False := by
  have hs := shape1 (r:=w.r1) (cfg.shape 1 (by decide))
  have he : w.r1.total = w.r1.a+w.r1.b := congrArg Row.total hs.symm
  have hcap := capacity_le (by decide) (partials w).2.1 cfg.pass
  have ha : w.r1.a ≤ directCap d (part1 w) 1 0 := by
    rw [direct1 _ _ _ (by decide)]
    exact hcap 0 (by decide)
  have hb : w.r1.b ≤ directCap d (part1 w) 1 1 := by
    rw [direct1 _ _ _ (by decide)]
    exact hcap 1 (by decide)
  have hv : v.b = w.r1.total := (cfg.rows 1 (by decide)).symm
  unfold check1 at h
  dsimp only at h
  rw [hv] at h
  have h := each_true h (le_min ha (by omega))
  rw [show w.r1.total-w.r1.a = w.r1.b by omega,hs] at h
  exact row2 cfg (skip_false h (not_lt.mpr hb))

theorem no_occupied (h : checkOcc d v w.r3 w.r4 w.r6 w.r7 = true) : False := by
  have hs := shape0 (r:=w.r0) (cfg.shape 0 (by decide))
  have he : w.r0.total = w.r0.a := congrArg Row.total hs.symm
  have ha : w.r0.a ≤ directCap d (part0 w) 0 0 := by
    rw [direct0]
    exact capacity_le (by decide) (partials w).1 cfg.pass 0 (by decide)
  have hv : v.c = w.r0.total := (cfg.rows 0 (by decide)).symm
  change (decide (directCap d (part0 w) 0 0 < v.c) ||
    check1 d v {part0 w with r0 := put0 v.c}) = true at h
  rw [hv,he,hs] at h
  exact row1 cfg (skip_false h (not_lt.mpr ha))

end Erdos699.Peaks.Eight.Quint.Geo.High
