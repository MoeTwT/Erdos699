module

public import Erdos699.EightGenusRules

/-!
# Checking the exact second moment at a single simple loss

A linear certificate can force the residual root to equal an integer and the
residual square to exceed the corresponding square.  This test handles the
four placements, including the binomial factor at either middle line.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Clash
open Finset Twelve SignedMoment CutGrid Cut
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {N : ℕ} {μ : GridPt → ℕ} {p : Pattern} {u v : Loss}

structure EndTest where
  s : Bool
  i : ℕ
  k : ℤ

def fixed (L S : Row) (c k : ℤ) : Cut.Price.Test :=
  ⟨Cut.add [k] (Cut.mul (-1) L), Cut.add [-k] L, Cut.add [-(c*(k*k))-1] S⟩

private theorem fixed_ok {L S : Row} {c : ℤ} (k : ℤ)
    (h : val μ S = c * val μ L ^ 2) :
    Cut.Price.Test.impossible (CutGrid.entries μ) (fixed L S c k) := by
  change 0 ≤ val μ (Cut.add [k] (Cut.mul (-1) L)) → 0 ≤ val μ (Cut.add [-k] L) →
    0 ≤ val μ (Cut.add [-(c*(k*k))-1] S) → False
  simp only [val_add,val_const,val_mul]
  intro h1 h2 h3
  have e : val μ L = k := by omega
  rw [h,e,pow_two] at h3
  omega

def test (u v : Loss) (w : EndTest) : Cut.Price.Test :=
  let s := w.s
  let k := w.k
  let a := sideGap u v s
  if w.i = 0 ∧ a = ⟨1,0,0,0⟩ then fixed (root02 s) (Cut.mul (-1) (curv s)) 1 k
  else if w.i = 1 ∧ a = ⟨0,1,0,0⟩ then fixed (slopeForm s) (curv s) 3 k
  else if w.i = 2 ∧ a = ⟨0,0,1,0⟩ then fixed (root02 s) (Cut.mul (-1) (curv s)) 3 k
  else if w.i = 3 ∧ a = ⟨0,0,0,1⟩ then fixed (slopeForm s) (curv s) 1 k
  else ⟨[-1],[],[]⟩

theorem test_ok (h : Conditions N μ p u v) (w : EndTest) :
    Cut.Price.Test.impossible (CutGrid.entries μ) (test u v w) := by
  unfold test
  dsimp only
  split
  next hw =>
    apply fixed_ok
    rw [val_mul,neg_one_mul,val_curv,val_root0,one_mul]
    exact (h.axis w.s).first hw.2
  split
  next hw =>
    apply fixed_ok
    rw [val_curv,val_root1]
    exact (h.axis w.s).second hw.2
  split
  next hw =>
    apply fixed_ok
    rw [val_mul,neg_one_mul,val_curv,val_root02]
    exact (h.axis w.s).third hw.2
  split
  next hw =>
    apply fixed_ok
    rw [val_curv,val_slope,one_mul]
    have hx := h.axis w.s
    rw [hw.2] at hx
    exact last_sq hx
  next =>
    intro hx _ _
    change 0 ≤ val μ [-1] at hx
    rw [val_const] at hx
    omega

theorem reject (h : Conditions N μ p u v) {ws : List Extra} {ts : List EndTest}
    {cert : Cut.Price.Proof} (hc : Cut.Price.run ((p.d-1)*(p.d-2)) N (ts.map (test u v))
      (eqs p u v) (rules p u v ws) cert = true) : False := by
  apply Cut.Price.run_reject h.energy h.support (ts:=ts.map (test u v)) _ (eqs_ok h)
    (c:=rules p u v ws) _ (p:=cert) hc
  · intro t ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
    exact test_ok h w
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact cap_ok h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
      exact extra_ok h w

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Clash
