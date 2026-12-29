module

public import Erdos699.EightActivePrice
public import Erdos699.EightThirdCheck
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orders on at most twenty-five positions

Orient the array by comparing the numbers of marked positions on the two
halves of the fifth section. The first three transverse lines satisfy an
additional inequality. If all three are saturated, their first moments
are affine. Otherwise their total deficit pays for a bound on the moments.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.ActiveGrid
open MvPolynomial Finset Twelve SignedMoment CutGrid Cut Cut.Active
open Nine (Quad)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

def half (μ : GridPt → ℕ) :=
  bit (μ (5,0)) + bit (μ (5,1)) + bit (μ (5,2))

def other (μ : GridPt → ℕ) :=
  bit (μ (5,3)) + bit (μ (5,4)) + bit (μ (5,5))

structure Frame (d : ℕ) (μ : GridPt → ℕ) : Prop where
  rows : FullRows (sectionOrder μ) d
  vert : Vertical μ
  axis : ∀ s, ∃ u, Priced.Parallel d μ s u
  genus : Price.energy (CutGrid.entries μ) ≤ (d-1)*(d-2)
  supp : Price.support (CutGrid.entries μ) ≤ 25
  order : other μ ≤ half μ
  bound : d ≤ 27

def eqs (d : ℕ) :=
  ([3,4,6,7] : List ℕ).map (fun t => Cut.add [-(d:ℤ)] (hor t 0)) ++ verticalEq

def firstCap (d : ℕ) :=
  Cut.add (mix 400 (Third.upper d (false,0)) 400 (Third.upper d (false,1))
    400 (Third.upper d (false,2)))
    (mix (-1) (col false 0 1) 2 (col false 1 1) (-1) (col false 2 1))

def cuts (d : ℕ) (m : Quad) :=
  Third.allLines.map (Third.upper d) ++ Third.lowers m ++ [firstCap d]

def marks : List Row :=
  [25 :: List.replicate 36 (-1), List.replicate 16 0 ++ [1,1,1,-1,-1,-1]]

def form (i : ℕ) : Row :=
  if i < 8 then hor i 0
  else if i < 16 then col (decide (12 ≤ i)) (i%4) 0
  else List.replicate (i-15) 0 ++ [1]

def branch (i u : ℕ) :=
  Tree.split (decide (i < 52)) (Cut.add [(u:ℤ)] (Cut.mul (-1) (form (if i < 52 then i else i-44))))

def verify (d : ℕ) (m : Quad) := check 36 ((d-1)*(d-2)) (eqs d) (cuts d m) marks

variable {d : ℕ} {μ : GridPt → ℕ} {m : Quad} (h : Frame d μ)
include h

private theorem firstCap_ok : 0 ≤ val μ (firstCap d) := by
  obtain ⟨u,hu⟩ := h.axis false
  have h0 := hu.totals 0 (by decide)
  have h1 := hu.totals 1 (by decide)
  have h2 := hu.totals 2 (by decide)
  have hq (i : ℕ) (hi : i ≤ 3) : moment μ false i ≤ 189 := by
    have hl := hu.totals i hi
    have hd := h.bound
    have hle : moment μ false i ≤ mass μ false i * 7 := by
      rw [mass,sum_mul]
      exact sum_le_sum fun t ht => Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp ht))
    omega
  have h₀ := hq 0 (by decide)
  have h₂ := hq 2 (by decide)
  simp only [firstCap,val_add,val_mix,Third.upper,val_const,val_mul,val_col0,val_col1]
  simp only [Priced.Loss.atLine] at h0 h1 h2
  by_cases hz : u.z = 0 ∧ u.a = 0 ∧ u.b = 0
  · have hw := (hu.origin hz.1).2.1 hz.2.1 hz.2.2
    omega
  omega

private theorem eqs_ok : Zeros (CutGrid.entries μ) (eqs d) := by
  intro r hr
  change val μ r = 0
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have ht' : t ∈ ({3,4,6,7} : Finset ℕ) := by simpa using ht
    rw [val_add,val_const,val_hor0 t (by simp at ht';omega),h.rows t ht']
    omega
  exact verticalEq_ok h.vert r hr

private theorem cuts_ok (hm : m.LE (Third.orders μ)) :
    Holds (CutGrid.entries μ) (cuts d m) := by
  intro r hr
  change 0 ≤ val μ r
  simp only [cuts,List.mem_append] at hr
  rcases hr with (hr|hr)|hr
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have ht : ∀ z ∈ Third.allLines, z.2 ≤ 3 := by decide
    obtain ⟨u,hu⟩ := h.axis z.1
    have hle := hu.totals z.2 (ht z hz)
    rw [Third.upper,val_add,val_const,val_mul,val_col0]
    omega
  · simp only [Third.lowers,List.mem_cons,List.not_mem_nil,or_false] at hr
    simp only [Quad.LE,Third.orders] at hm
    rcases hr with rfl|rfl|rfl|rfl <;>
      rw [val_add,val_const,val_hor0 _ (by decide)] <;> omega
  · obtain rfl := List.mem_singleton.mp hr
    exact firstCap_ok h

omit h in
private theorem supp_dot (x : List ℕ) :
    dot (flags x) (List.replicate x.length (-1)) = -(Price.support x : ℤ) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons,List.replicate_succ,show flags (a::x) = bit a :: flags x by rfl,dot,ih]
    by_cases ha : 0 < a <;> simp [Price.support,bit,ha]

private theorem marks_ok : Holds (flags (CutGrid.entries μ)) marks := by
  intro r hr
  simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · have he : (CutGrid.entries μ).length = 36 := by simp [CutGrid.entries,pts]
    rw [dot,← he,supp_dot,Nat.cast_one,mul_one]
    have hs := h.supp
    omega
  · have he : dot (1 :: flags (CutGrid.entries μ))
        (List.replicate 16 0 ++ [1,1,1,-1,-1,-1]) = (half μ : ℤ) - other μ := by
      simp [half,other,CutGrid.entries,pts,flags,dot,List.replicate_succ]
      ring
    rw [he]
    exact sub_nonneg.mpr (Int.ofNat_le.mpr h.order)

theorem reject (hm : m.LE (Third.orders μ)) {p : Tree}
    (hp : verify d m p = true) : False :=
  Active.reject (by simp [CutGrid.entries,pts]) h.genus (eqs_ok h) (cuts_ok h hm) (marks_ok h) hp

end Erdos699.Peaks.Eight.Quint.Geo.ActiveGrid
