module

public import Erdos699.EightGenusExtract
public import Erdos699.EightExtendedOrders
import Mathlib.Data.List.GetD

/-!
# Certificates for a missing mark on row three

The equations are the four saturated rows, their three moments, and
one missing entry. A branch can record saturation of a transverse
line. Three such equalities give another moment equation.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Third
open MvPolynomial Finset Twelve CutGrid SignedMoment Cut
open Nine (Quad)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def orders (μ : GridPt → ℕ) : Quad :=
  ⟨sectionOrder μ 5,sectionOrder μ 1,sectionOrder μ 0,sectionOrder μ 2⟩

structure Frame (d i : ℕ) (μ : GridPt → ℕ) : Prop where
  rows : FullRows (sectionOrder μ) d
  vert : Vertical μ
  axis : ∀ s, ∃ u, Priced.Parallel d μ s u
  genus : Price.energy (CutGrid.entries μ) ≤ (d-1)*(d-2)
  missing : μ (3,i) = 0
  bounds : i ≤ 3

abbrev Pick := Bool × ℕ

def moments (a : List Pick) (s : Bool) : List Row :=
  [if (s,0) ∈ a ∧ (s,1) ∈ a ∧ (s,2) ∈ a then
      mix 1 (col s 0 1) (-2) (col s 1 1) 1 (col s 2 1) else [],
   if (s,0) ∈ a ∧ (s,1) ∈ a ∧ (s,3) ∈ a then
      mix 2 (col s 0 1) (-3) (col s 1 1) 1 (col s 3 1) else []]

def upper (d : ℕ) (z : Pick) := Cut.add [(d:ℤ)] (Cut.mul (-1) (col z.1 z.2 0))

def eqs (d i : ℕ) (a : List Pick) :=
  ([3,4,6,7] : List ℕ).map (fun t => Cut.add [-(d:ℤ)] (hor t 0)) ++
    verticalEq ++ [cell 3 i] ++ a.map (upper d) ++ moments a false ++ moments a true

def allLines : List Pick :=
  [(false,0),(false,1),(false,2),(false,3),(true,0),(true,1),(true,2),(true,3)]

def lowers (m : Quad) :=
  [Cut.add [-(m.a:ℤ)] (hor 5 0),Cut.add [-(m.b:ℤ)] (hor 1 0),
   Cut.add [-(m.c:ℤ)] (hor 0 0),Cut.add [-(m.d:ℤ)] (hor 2 0)]

def cuts (d : ℕ) (m : Quad) (b : List Pick) :=
  allLines.map (upper d) ++ lowers m ++ b.map (fun z => Cut.add [-1] (upper d z))

inductive Tree
  | leaf (w : Price.Witness)
  | test (z : Pick) (yes no : Tree)

def check (d i : ℕ) (m : Quad) (a b : List Pick) : Tree → Bool
  | .leaf w => Price.check ((d-1)*(d-2)) 36 (eqs d i a) (cuts d m b) (.done w)
  | .test z y n => decide (z.2 ≤ 3) && check d i m (z::a) b y && check d i m a (z::b) n

variable {d i : ℕ} {μ : GridPt → ℕ} {m : Quad} {a b : List Pick} (h : Frame d i μ)
include h

private theorem upper_ok (z : Pick) (hz : z.2 ≤ 3) : mass μ z.1 z.2 ≤ d := by
  obtain ⟨u,hu⟩ := h.axis z.1
  exact (Nat.le_add_right _ _).trans (hu.totals z.2 hz).le

private theorem moments_ok (ha : ∀ z ∈ a, mass μ z.1 z.2 = d) (s : Bool) :
    Zeros (CutGrid.entries μ) (moments a s) := by
  obtain ⟨u,hu⟩ := h.axis s
  have zero (j : ℕ) (hj : j ≤ 3) (hz : (s,j) ∈ a) : u.atLine j = 0 := by
    have he : mass μ s j = d := ha (s,j) hz
    have ht := hu.totals j hj
    omega
  intro r hr
  change val μ r = 0
  simp only [moments,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · split
    next ha' =>
      have hw := (hu.origin (zero 0 (by decide) ha'.1)).2.1
        (zero 1 (by decide) ha'.2.1) (zero 2 (by decide) ha'.2.2)
      simp only [val_mix,val_col1]
      omega
    next => rfl
  · split
    next ha' =>
      have hw := (hu.origin (zero 0 (by decide) ha'.1)).2.2.1
        (zero 1 (by decide) ha'.2.1) (zero 3 (by decide) ha'.2.2)
      simp only [val_mix,val_col1]
      omega
    next => rfl

private theorem eqs_ok (ha : ∀ z ∈ a, mass μ z.1 z.2 = d) :
    Zeros (CutGrid.entries μ) (eqs d i a) := by
  intro r hr
  change val μ r = 0
  simp only [eqs,List.mem_append] at hr
  rcases hr with ((((hr|hr)|hr)|hr)|hr)|hr
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have ht' : t ∈ ({3,4,6,7} : Finset ℕ) := by simpa using ht
    rw [val_add,val_const,val_hor0 t (by simp at ht';omega),h.rows t ht']
    omega
  · exact verticalEq_ok h.vert r hr
  · obtain rfl := List.mem_singleton.mp hr
    rw [val_cell 3 i (by decide) h.bounds,h.missing,Nat.cast_zero]
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    rw [upper,val_add,val_const,val_mul,val_col0,ha z hz]
    omega
  · exact moments_ok h ha false r hr
  · exact moments_ok h ha true r hr

private theorem cuts_ok (hm : m.LE (orders μ)) (hb : ∀ z ∈ b, mass μ z.1 z.2 < d) :
    Holds (CutGrid.entries μ) (cuts d m b) := by
  intro r hr
  change 0 ≤ val μ r
  simp only [cuts,List.mem_append] at hr
  rcases hr with (hr|hr)|hr
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have ht : ∀ z ∈ allLines, z.2 ≤ 3 := by decide
    have hle := upper_ok h z (ht z hz)
    rw [upper,val_add,val_const,val_mul,val_col0]
    omega
  · simp only [lowers,List.mem_cons,List.not_mem_nil,or_false] at hr
    simp only [Quad.LE,orders] at hm
    rcases hr with rfl|rfl|rfl|rfl <;>
      rw [val_add,val_const,val_hor0 _ (by decide)] <;> omega
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have hlt := hb z hz
    rw [val_add,val_const,upper,val_add,val_const,val_mul,val_col0]
    omega

theorem reject (hm : m.LE (orders μ)) {p : Tree}
    (ha : ∀ z ∈ a, mass μ z.1 z.2 = d) (hb : ∀ z ∈ b, mass μ z.1 z.2 < d)
    (hp : check d i m a b p = true) : False := by
  induction p generalizing a b with
  | leaf w =>
    have hn : Price.support (CutGrid.entries μ) ≤ 36 := by
      simpa only [Price.support,CutGrid.entries,List.length_map,show pts.length = 36 by decide]
        using (List.length_filter_le (fun m : ℕ => decide (0 < m)) (CutGrid.entries μ))
    exact Price.reject h.genus hn (eqs_ok h ha) (cuts_ok h hm hb) (p:=.done w) hp
  | test z y n hy hn =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hp
    rcases (upper_ok h z hp.1.1).eq_or_lt with he|hlt
    · exact hy (fun z' hz' => (List.mem_cons.mp hz').elim (fun h => h.symm ▸ he) (ha z')) hb hp.1.2
    exact hn ha (fun z' hz' => (List.mem_cons.mp hz').elim (fun h => h.symm ▸ hlt) (hb z')) hp.2

theorem root_reject (hm : m.LE (orders μ)) {p : Tree}
    (hp : check d i m [] [] p = true) : False :=
  reject h hm (by simp) (by simp) hp

end Erdos699.Peaks.Eight.Quint.Geo.Third
