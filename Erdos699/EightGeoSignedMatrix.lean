module

public import Erdos699.EightGeoSignedVector
import Mathlib.Tactic.Ring

/-!
# The linear system checked for each pair of axis deficits
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.CutGrid
open Finset Twelve SignedMoment Cut
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {μ : GridPt → ℕ} {p : Pattern} {u v : Gap}

def mix (a : ℤ) (x : Row) (b : ℤ) (y : Row) (c : ℤ) (z : Row) :=
  Cut.add (Cut.mul a x) (Cut.add (Cut.mul b y) (Cut.mul c z))

theorem val_mix (a : ℤ) (x : Row) (b : ℤ) (y : Row) (c : ℤ) (z : Row) :
    val μ (mix a x b y c z) = a * val μ x + (b * val μ y + c * val μ z) := by
  simp only [mix,val_add,val_mul]

def curv (s : Bool) := Cut.add (col s 0 2) (mix (-3) (col s 1 2) 3 (col s 2 2) (-1) (col s 3 2))
def slopeForm (s : Bool) := mix (-1) (col s 1 1) 2 (col s 2 1) (-1) (col s 3 1)

theorem val_curv (s : Bool) : val μ (curv s) = residualSq μ s := by
  simp only [curv,val_add,val_mix,val_col2,residualSq]
  ring

theorem val_slope (s : Bool) : val μ (slopeForm s) = SignedMoment.residual μ s := by
  simp only [slopeForm,val_mix,val_col1,SignedMoment.residual]
  ring

def verticalEq : List Row :=
  [mix 2 (hor 3 1) (-3) (hor 4 1) 1 (hor 6 1),
   mix 3 (hor 3 1) (-4) (hor 4 1) 1 (hor 7 1),
   Cut.add (hor 7 2) (mix (-1) (hor 3 2) 2 (hor 4 2) (-2) (hor 6 2))]

def axisEq (s : Bool) (v : Gap) : List Row :=
  [if v.a = 0 ∧ v.b = 0 then mix 1 (col s 0 1) (-2) (col s 1 1) 1 (col s 2 1) else [],
   if v.a = 0 ∧ v.c = 0 then mix 2 (col s 0 1) (-3) (col s 1 1) 1 (col s 3 1) else [],
   if v.b = 0 ∧ v.c = 0 then mix 1 (col s 0 1) (-3) (col s 2 1) 2 (col s 3 1) else [],
   if v.a = 0 ∧ v.b = 0 ∧ v.c = 0 then Cut.mul (-1) (curv s) else []]

def totals (p : Pattern) := (List.range 8).map fun t => Cut.add [-(p.row t:ℤ)] (hor t 0)
def axes (d : ℕ) (s : Bool) (v : Gap) := (List.range 4).map fun i =>
  Cut.add [(v.atLine i:ℤ) - d] (col s i 0)

def equations (p : Pattern) (u v : Gap) :=
  totals p ++ axes p.d false u ++ axes p.d true v ++ axisEq false u ++ axisEq true v ++ verticalEq

theorem verticalEq_ok (h : Vertical μ) : Zeros (entries μ) verticalEq := by
  intro r hr
  change val μ r = 0
  simp only [verticalEq,List.mem_cons,List.not_mem_nil,or_false] at hr
  unfold Vertical at h
  rcases hr with rfl|rfl|rfl <;>
    simp only [val_add,val_mix,val_hor1 3 (by decide),val_hor1 4 (by decide),
      val_hor1 6 (by decide),val_hor1 7 (by decide),val_hor2 3 (by decide),
      val_hor2 4 (by decide),val_hor2 6 (by decide),val_hor2 7 (by decide)] <;> omega

theorem axisEq_ok {d : ℕ} {s : Bool} (h : Axis μ s d v) :
    Zeros (entries μ) (axisEq s v) := by
  obtain ⟨_,h1,h2,h3,h4,_⟩ := h
  intro r hr
  change val μ r = 0
  simp only [axisEq,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · split
    · next ha => have := h1 ha.1 ha.2; simp only [val_mix,val_col1]; omega
    · rfl
  · split
    · next ha => have := h2 ha.1 ha.2; simp only [val_mix,val_col1]; omega
    · rfl
  · split
    · next ha => have := h3 ha.1 ha.2; simp only [val_mix,val_col1]; omega
    · rfl
  · split
    · next ha =>
        have := h4 ha.1 ha.2.1 ha.2.2
        simp only [val_mul,val_curv,residualSq]
        omega
    · rfl

theorem totals_ok (h : Data μ p u v) : Zeros (entries μ) (totals p) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ht' := List.mem_range.mp ht
  change val μ _ = 0
  rw [val_add,val_const,val_hor0 t ht',h.row t ht']
  omega

theorem axes_ok {d : ℕ} {s : Bool} (h : Axis μ s d v) :
    Zeros (entries μ) (axes d s v) := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  change val μ _ = 0
  rw [val_add,val_const,val_col0]
  have := h.1 i (by omega)
  omega

theorem equations_ok (h : Data μ p u v) : Zeros (entries μ) (equations p u v) := by
  intro r hr
  simp only [equations,List.mem_append] at hr
  rcases hr with ((((hr|hr)|hr)|hr)|hr)|hr
  · exact totals_ok h r hr
  · exact axes_ok (h.axis false) r hr
  · exact axes_ok (h.axis true) r hr
  · exact axisEq_ok (h.axis false) r hr
  · exact axisEq_ok (h.axis true) r hr
  · exact verticalEq_ok h.vert r hr

def capForm (p : Pattern) (u v : Gap) :=
  Cut.add [(p.w:ℤ) - u.cost - v.cost] (Cut.add
    (Cut.mul (-2) (Cut.add (cell 5 0) (cell 5 5)))
    (Cut.mul (-4) (Cut.add (cell 7 0) (cell 7 7))))

theorem cap_ok (h : Data μ p u v) : 0 ≤ val μ (capForm p u v) := by
  have hc := h.cap
  unfold endpointCost at hc
  simp only [capForm,val_add,val_const,val_mul,val_cell 5 0 (by decide) (by decide),
    val_cell 5 5 (by decide) (by decide),val_cell 7 0 (by decide) (by decide),
    val_cell 7 7 (by decide) (by decide)]
  omega

inductive Extra where
  | hit (s : Bool) (t i : ℕ)
  | tangent (s : Bool) (k : ℤ)

def extraForm (p : Pattern) (u v : Gap) : Extra → Row
  | .hit s t i =>
    if p.w ≤ 10 + u.cost + v.cost ∧ t ∈ ({3,4,6,7} : Finset ℕ) ∧ i ≤ 2 ∧
        (t = 7 → 0 < i) ∧ (gap u v s).atLine i = 0 then
      Cut.add [-1] (Cut.add (cell 7 (coord s 7 0)) (cell t (coord s t i)))
    else []
  | .tangent s k =>
    let g := gap u v s
    if g.a = 0 ∧ g.b = 0 ∧ g.c = 1 then
      Cut.add [k*(k+1)] (Cut.add (curv s) (Cut.mul (-(2*k+1)) (slopeForm s)))
    else []

private theorem tangent (x k : ℤ) : 0 ≤ k*(k+1) + (x^2 + -(2*k+1)*x) := by
  rw [show k*(k+1) + (x^2 + -(2*k+1)*x) = (x-k)*(x-k-1) by ring]
  by_cases h : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem extra_ok (h : Data μ p u v) (w : Extra) : 0 ≤ val μ (extraForm p u v w) := by
  cases w with
  | hit s t i =>
    rw [extraForm]
    split
    next ha =>
      obtain ⟨hw,ht,hi,h7,hg⟩ := ha
      have hx := h.cross hw s t i ht hi h7 hg
      have ht' : t < 8 := by simp at ht; omega
      have he : coord s 7 0 ≤ 7 := by cases s <;> decide
      have hi' : coord s t i ≤ t := by
        cases s
        · simp [coord] ; simp at ht; omega
        · exact Nat.sub_le _ _
      rw [val_add,val_add,val_const,val_cell _ _ (by decide) he,val_cell _ _ ht' hi']
      omega
    next => exact le_rfl
  | tangent s k =>
    simp only [extraForm]
    split
    next ha =>
      have hx := (h.axis s).2.2.2.2.2 ha.1 ha.2.1 ha.2.2
      rw [val_add,val_add,val_const,val_curv,val_mul,val_slope,hx]
      exact tangent _ _
    next => exact le_rfl

def constraints (p : Pattern) (u v : Gap) (ws : List Extra) :=
  capForm p u v :: ws.map (extraForm p u v)

def valid (p : Pattern) (u v : Gap) (ws : List Extra) (cert : Proof) : Bool :=
  check (equations p u v) (constraints p u v ws) cert

theorem impossible (h : Data μ p u v) {ws : List Extra} {cert : Proof}
    (hc : valid p u v ws cert = true) : False := by
  apply Cut.reject (equations_ok h) (c:=constraints p u v ws) (p:=cert) _ hc
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact cap_ok h
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    exact extra_ok h w

end Erdos699.Peaks.Eight.Quint.Geo.CutGrid
