module

public import Erdos699.EightDoubleRow
import Mathlib.Data.List.Range
import Mathlib.Data.List.Basic

/-!
# Sections containing only double and triple zeros

The seven entries to the right of the origin are drawn from a three
element set. The first entry is determined by the required total.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Wide
set_option Elab.async false
set_option maxHeartbeats 1500000

def choices (t i : ℕ) : List ℕ :=
  if i ≤ t then [0,2,3] else [0]

def sections (t n : ℕ) : List Row :=
  (choices t 7).flatMap fun h =>
  (choices t 6).flatMap fun g =>
  (choices t 5).flatMap fun f =>
  (choices t 4).flatMap fun e =>
  (choices t 3).flatMap fun d =>
  (choices t 2).flatMap fun c =>
  (choices t 1).flatMap fun b =>
    let u := b+c+d+e+f+g+h
    if u = n ∨ u+2 = n ∨ u+3 = n then [⟨n-u,b,c,d,e,f,g,h⟩] else []

def positive (t : ℕ) : List Row :=
  [2,3,4,5].flatMap fun n => sections t n

def Valid (t : ℕ) (r : Row) : Prop :=
  (∀ s < 8, r.get s = 0 ∨ r.get s = 2 ∨ r.get s = 3) ∧
    ∀ s < 8, t < s → r.get s = 0

private theorem choice {t i : ℕ} {r : Row} (hr : Valid t r) (hi : i < 8) :
    r.get i ∈ choices t i := by
  unfold choices
  split
  · simpa using hr.1 i hi
  next h => simp [hr.2 i hi (by omega)]

theorem mem_sections {t n : ℕ} {r : Row} (hr : Valid t r) (hd : r.total = n) :
    r ∈ sections t n := by
  unfold sections
  refine List.mem_flatMap.mpr ⟨r.h,choice hr (i:=7) (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨r.g,choice hr (i:=6) (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨r.f,choice hr (i:=5) (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨r.e,choice hr (i:=4) (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨r.d,choice hr (i:=3) (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨r.c,choice hr (i:=2) (by decide),?_⟩
  refine List.mem_flatMap.mpr ⟨r.b,choice hr (i:=1) (by decide),?_⟩
  have h0 : r.a = 0 ∨ r.a = 2 ∨ r.a = 3 := hr.1 0 (by decide)
  unfold Row.total at hd
  dsimp only
  rw [ite_eq_left (by omega),show n-(r.b+r.c+r.d+r.e+r.f+r.g+r.h) = r.a by omega]
  exact List.mem_cons_self

theorem mem_positive {t : ℕ} {r : Row} (hr : Valid t r)
    (hl : 2 ≤ r.total) (hu : r.total ≤ 5) : r ∈ positive t :=
  List.mem_flatMap.mpr ⟨r.total,by simp; omega,mem_sections hr rfl⟩

end Erdos699.Peaks.Eight.Quint.Geo
