module

public import Erdos699.EightGeoSignedSchema16
import Mathlib.Tactic.Ring

/-!
# Encoding the equations and endpoint constraints in degree sixteen
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
open Finset Twelve SignedMoment CutGrid Cut
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {μ : GridPt → ℕ} {p : Pattern} {u v : Loss}

def lineEq (s : Bool) (v : Loss) := (List.range 4).map fun i =>
  Cut.add [(v.atLine i:ℤ) - 16] (col s i 0)

def momentEq (s : Bool) (v : Loss) :=
  if v.z = 0 then axisEq s v.tail else
    [if v.a = 0 ∧ v.b = 0 ∧ v.c = 0 then
      mix 1 (col s 1 1) (-2) (col s 2 1) 1 (col s 3 1) else []]

def eqs (p : Pattern) (u v : Loss) :=
  totals p ++ lineEq false u ++ lineEq true v ++ momentEq false u ++ momentEq true v ++ verticalEq

theorem totals_valid (h : Conditions μ p u v) : Zeros (CutGrid.entries μ) (totals p) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ht' := List.mem_range.mp ht
  change val μ _ = 0
  rw [val_add,val_const,val_hor0 t ht',h.row t ht']
  omega

theorem lineEq_valid {s : Bool} (h : Parallel μ s v) :
    Zeros (CutGrid.entries μ) (lineEq s v) := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  change val μ _ = 0
  rw [val_add,val_const,val_col0]
  have := h.totals i (by omega)
  omega

theorem momentEq_valid {s : Bool} (h : Parallel μ s v) :
    Zeros (CutGrid.entries μ) (momentEq s v) := by
  rw [momentEq]
  split
  next hz => exact axisEq_ok (h.origin hz)
  next =>
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    change val μ _ = 0
    split
    next hh =>
      have := h.linear hh.1 hh.2.1 hh.2.2
      simp only [val_mix,val_col1]
      omega
    next => rfl

theorem eqs_ok (h : Conditions μ p u v) : Zeros (CutGrid.entries μ) (eqs p u v) := by
  intro r hr
  simp only [eqs,List.mem_append] at hr
  rcases hr with ((((hr|hr)|hr)|hr)|hr)|hr
  · exact totals_valid h r hr
  · exact lineEq_valid (h.axis false) r hr
  · exact lineEq_valid (h.axis true) r hr
  · exact momentEq_valid (h.axis false) r hr
  · exact momentEq_valid (h.axis true) r hr
  · exact verticalEq_ok h.vert r hr

def cap (p : Pattern) (u v : Loss) :=
  Cut.add [(p.w:ℤ) - u.cost - v.cost] (Cut.add
    (Cut.mul (-2) (Cut.add (cell 5 0) (cell 5 5)))
    (Cut.mul (-4) (Cut.add (cell 7 0) (cell 7 7))))

theorem cap_ok (h : Conditions μ p u v) : 0 ≤ val μ (cap p u v) := by
  have hc := h.cap
  unfold endpointCost at hc
  simp only [cap,val_add,val_const,val_mul,val_cell 5 0 (by decide) (by decide),
    val_cell 5 5 (by decide) (by decide),val_cell 7 0 (by decide) (by decide),
    val_cell 7 7 (by decide) (by decide)]
  omega

def root02 (s : Bool) := mix (-1) (col s 0 1) 2 (col s 1 1) (-1) (col s 2 1)
def root3 (s : Bool) := mix (-2) (col s 0 1) 3 (col s 1 1) (-1) (col s 3 1)

theorem val_root02 (s : Bool) : val μ (root02 s) = r2 μ s := by
  simp only [root02,val_mix,val_col1,r2]
  ring

theorem val_root3 (s : Bool) : val μ (root3 s) = r3 μ s := by
  simp only [root3,val_mix,val_col1,r3]
  ring

theorem val_root1 (s : Bool) : val μ (slopeForm s) = r1 μ s := by
  simp only [slopeForm,val_mix,val_col1,r1]
  ring

theorem val_root0 (s : Bool) : val μ (root02 s) = r0 μ s := by
  simp only [root02,val_mix,val_col1,r0]
  ring

inductive Extra where
  | hit (s : Bool) (t i : ℕ)
  | tangent (s : Bool) (k : ℤ)
  | zero (s : Bool) (k : ℤ)
  | one (s : Bool) (k : ℤ)

def extra (u v : Loss) : Extra → Row
  | .hit s t i =>
    if t ∈ ({3,4,6,7} : Finset ℕ) ∧ i ≤ 2 ∧ (t = 7 → 0 < i) ∧
        (sideGap u v s).z = 0 ∧ (sideGap u v s).atLine i = 0 then
      Cut.add [-3] (Cut.add (Cut.mul 3 (Cut.add (cell 7 (coord s 7 0)) (cell t (coord s t i))))
        (cell 7 (coord (!s) 7 0)))
    else []
  | .tangent s k =>
    if sideGap u v s = ⟨0,0,0,1⟩ then
      Cut.add [k*(k+1)] (Cut.add (curv s) (Cut.mul (-(2*k+1)) (slopeForm s)))
    else []
  | .zero s k =>
    if sideGap u v s = ⟨1,0,0,0⟩ then
      Cut.add [k*(k+1)] (Cut.add (Cut.mul (-1) (curv s)) (Cut.mul (-(2*k+1)) (root02 s)))
    else []
  | .one s k =>
    if sideGap u v s = ⟨0,1,0,0⟩ then
      Cut.add [3*k*(k+1)] (Cut.add (curv s) (Cut.mul (-(3*(2*k+1))) (slopeForm s)))
    else []

theorem tangent (x k : ℤ) : 0 ≤ k*(k+1) + (x^2 + -(2*k+1)*x) := by
  rw [show k*(k+1) + (x^2 + -(2*k+1)*x) = (x-k)*(x-k-1) by ring]
  by_cases h : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem last_sq {s : Bool} (h : Parallel μ s ⟨0,0,0,1⟩) :
    residualSq μ s = SignedMoment.residual μ s ^ 2 :=
  (h.origin rfl).2.2.2.2.2 rfl rfl rfl

theorem extra_ok (h : Conditions μ p u v) (w : Extra) : 0 ≤ val μ (extra u v w) := by
  cases w with
  | hit s t i =>
    rw [extra]
    split
    next ha =>
      obtain ⟨ht,hi,h7,hz,hg⟩ := ha
      have hx := h.cross s t i ht hi h7 hz hg
      have ht' : t < 8 := by simp at ht; omega
      have he : coord s 7 0 ≤ 7 := by cases s <;> decide
      have he' : coord (!s) 7 0 ≤ 7 := by cases s <;> decide
      have hi' : coord s t i ≤ t := by
        cases s
        · simp [coord]; simp at ht; omega
        · exact Nat.sub_le _ _
      simp only [val_add,val_mul,val_const,val_cell _ _ (by decide) he,
        val_cell _ _ (by decide) he',val_cell _ _ ht' hi']
      omega
    next => exact le_rfl
  | tangent s k =>
    rw [extra]
    split
    next ha =>
      have hx := h.axis s
      rw [ha] at hx
      rw [val_add,val_add,val_const,val_curv,val_mul,val_slope,last_sq hx]
      exact tangent _ _
    next => exact le_rfl
  | zero s k =>
    rw [extra]
    split
    next ha =>
      have hx := (h.axis s).first ha
      simp only [val_add,val_const,val_mul,val_curv,val_root0,neg_one_mul,hx]
      exact tangent _ _
    next => exact le_rfl
  | one s k =>
    rw [extra]
    split
    next ha =>
      have hx := (h.axis s).second ha
      simp only [val_add,val_const,val_mul,val_curv,val_root1,hx]
      have hh := mul_nonneg (by decide : (0:ℤ) ≤ 3) (tangent (r1 μ s) k)
      convert hh using 1
      ring
    next => exact le_rfl

inductive EndTest where
  | single (s : Bool) (k dummy : ℤ)
  | pair (s : Bool) (k b : ℤ)

def test (u v : Loss) : EndTest → Cut.Price.Test
  | .single s k _ =>
    if sideGap u v s = ⟨0,0,0,1⟩ then
      ⟨Cut.add [k] (Cut.mul (-1) (slopeForm s)),
        Cut.add [-k] (slopeForm s),Cut.add [-(k*k)-1] (curv s)⟩
    else ⟨[-1],[],[]⟩
  | .pair s k b =>
    if sideGap u v s = ⟨0,0,1,1⟩ then
      ⟨Cut.add [k] (Cut.mul (-1) (root02 s)),Cut.add [-k] (root02 s),
        Cut.add [-(3*k*k)-b*(b+1)-1] (Cut.add (Cut.mul (2*b+1) (root3 s)) (Cut.mul (-1) (curv s)))⟩
    else ⟨[-1],[],[]⟩

theorem test_ok (h : Conditions μ p u v) (w : EndTest) :
    Cut.Price.Test.impossible (CutGrid.entries μ) (test u v w) := by
  unfold Cut.Price.Test.impossible
  change 0 ≤ val μ _ → 0 ≤ val μ _ → 0 ≤ val μ _ → False
  cases w with
  | single s k _ =>
    rw [test]
    split
    next ha =>
      have hx := h.axis s
      rw [ha] at hx
      simp only [val_add,val_const,val_mul,val_slope,val_curv,last_sq hx]
      intro h1 h2 h3
      have he : SignedMoment.residual μ s = k := by omega
      rw [he,pow_two] at h3
      omega
    next =>
      simp only [val_const]
      omega
  | pair s k b =>
    rw [test]
    split
    next ha =>
      have hx := (h.axis s).pair ha
      simp only [val_add,val_const,val_mul,val_root02,val_root3,val_curv]
      intro h1 h2 h3
      have he : r2 μ s = k := by omega
      rw [he] at hx
      have hb := tangent (r3 μ s) b
      rw [neg_mul] at hb
      rw [mul_assoc 3 k k,← pow_two] at h3
      omega
    next =>
      simp only [val_const]
      omega

def rules (p : Pattern) (u v : Loss) (ws : List Extra) :=
  cap p u v :: ws.map (extra u v)

def valid (p : Pattern) (u v : Loss) (ws : List Extra) (ts : List EndTest)
    (cert : Cut.Price.Proof) : Bool :=
  Cut.Price.run 210 36 (ts.map (test u v)) (eqs p u v) (rules p u v ws) cert

theorem impossible (h : Conditions μ p u v) {ws : List Extra} {ts : List EndTest}
    {cert : Cut.Price.Proof} (hc : valid p u v ws ts cert = true) : False := by
  have hn : Cut.Price.support (CutGrid.entries μ) ≤ 36 :=
    (List.length_filter_le _ _).trans (by simp [CutGrid.entries,pts])
  apply Cut.Price.run_reject h.energy hn (ts:=ts.map (test u v)) _ (eqs_ok h)
    (c:=rules p u v ws) _ (p:=cert) hc
  · intro t ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
    exact test_ok h w
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact cap_ok h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
      exact extra_ok h w

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
