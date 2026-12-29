module

public import Erdos699.EightGeoSignedFacts
public import Erdos699.EightGeoSignedCut
import Mathlib.Tactic.Ring

/-!
# Encoding the triangle in integer linear forms
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.CutGrid
open Finset Twelve SignedMoment Cut
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def pts : List GridPt :=
  [(0,0),
   (1,0),(1,1),
   (2,0),(2,1),(2,2),
   (3,0),(3,1),(3,2),(3,3),
   (4,0),(4,1),(4,2),(4,3),(4,4),
   (5,0),(5,1),(5,2),(5,3),(5,4),(5,5),
   (6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),
   (7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,7)]

def entries (μ : GridPt → ℕ) := pts.map μ
def raw (f : ℕ → ℕ → ℤ) : Row := 0 :: pts.map (fun p => f p.1 p.2)
def val (μ : GridPt → ℕ) (r : Row) := Cut.dot (1::entries μ) r

variable {μ : GridPt → ℕ}

theorem val_add (a b : Row) : val μ (Cut.add a b) = val μ a + val μ b :=
  dot_add _ _ _

theorem val_mul (k : ℤ) (r : Row) : val μ (Cut.mul k r) = k * val μ r :=
  dot_mul _ _ _

theorem val_const (k : ℤ) : val μ [k] = k := by
  simp [val,entries,pts,dot]

theorem val_raw (μ : GridPt → ℕ) (f : ℕ → ℕ → ℤ) :
    val μ (raw f) = ∑ t ∈ range 8, ∑ i ∈ range (t+1), f t i * μ (t,i) := by
  simp [val,entries,pts,raw,dot,sum_range_succ,add_assoc]

def row (t : ℕ) (f : ℕ → ℤ) : Row :=
  raw (fun j i => if j = t then f i else 0)

theorem val_row (t : ℕ) (ht : t < 8) (f : ℕ → ℤ) :
    val μ (row t f) = ∑ i ∈ range (t+1), f i * μ (t,i) := by
  rw [row,val_raw,sum_eq_single t]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun hn => (hn (mem_range.mpr ht)).elim

def cell (t i : ℕ) := row t (fun j => if j = i then 1 else 0)

theorem val_cell (t i : ℕ) (ht : t < 8) (hi : i ≤ t) :
    val μ (cell t i) = (μ (t,i) : ℤ) := by
  rw [cell,val_row t ht,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun hn => (hn (mem_range.mpr (by omega))).elim

def hor (t k : ℕ) := row t (fun i => (i:ℤ)^k)

theorem val_hor0 (t : ℕ) (ht : t < 8) :
    val μ (hor t 0) = (sectionOrder μ t : ℤ) := by
  rw [hor,val_row t ht]
  simp [sectionOrder]

theorem val_hor1 (t : ℕ) (ht : t < 8) :
    val μ (hor t 1) = (fstRow μ t : ℤ) := by
  rw [hor,val_row t ht]
  simp [fstRow,Wide.first,mul_comm]

theorem val_hor2 (t : ℕ) (ht : t < 8) :
    val μ (hor t 2) = (sndRow μ t : ℤ) := by
  rw [hor,val_row t ht]
  simp [sndRow,Wide.second,mul_comm]

def col (s : Bool) (i k : ℕ) : Row :=
  raw (fun t j => if i ≤ t ∧ j = coord s t i then (t:ℤ)^k else 0)

theorem val_col (s : Bool) (i k : ℕ) :
    val μ (col s i k) = ∑ t ∈ range 8, (part μ s i t : ℤ)*(t:ℤ)^k := by
  rw [col,val_raw]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : i ≤ t
  · rw [sum_eq_single (coord s t i)]
    · simp [part,h,mul_comm]
    · intro j _ hj
      simp [hj]
    · intro hn
      have hi : coord s t i ≤ t := by cases s <;> simp [coord]; omega
      exact (hn (mem_range.mpr (by omega))).elim
  · simp [h,part]

theorem val_col0 (s : Bool) (i : ℕ) :
    val μ (col s i 0) = (mass μ s i : ℤ) := by
  simp [val_col,mass]

theorem val_col1 (s : Bool) (i : ℕ) :
    val μ (col s i 1) = (moment μ s i : ℤ) := by
  simp [val_col,moment,Wide.first]

theorem val_col2 (s : Bool) (i : ℕ) :
    val μ (col s i 2) = (sq μ s i : ℤ) := by
  simp [val_col,SignedMoment.sq,Wide.second]

end Erdos699.Peaks.Eight.Quint.Geo.CutGrid
