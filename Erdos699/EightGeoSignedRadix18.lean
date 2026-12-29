module

public import Erdos699.EightGenusRules
import Mathlib.Data.List.GetD

/-!
# Enforcing the support bound when every multiplicity is determined

At degree eighteen the individual orders are below eighteen by the
genus bound. Two linear inequalities determine the entire vector by
uniqueness of base-eighteen expansion. This allows the checker to count
the nonzero entries at a terminal node.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
open Cut Cut.Price CutGrid
set_option Elab.async false
set_option maxHeartbeats 2000000

def powers : ℕ → Row
  | 0 => []
  | k+1 => 1 :: Cut.mul 18 (powers k)

private theorem digit {a : ℕ} {x : List ℕ} (he : energy (a::x) ≤ 272) :
    a < 18 ∧ energy x ≤ 272 := by
  have hh : a*(a-1) + energy x ≤ 272 := he
  constructor
  · by_contra! ha
    have h := Nat.mul_le_mul ha (show 17 ≤ a-1 by omega)
    omega
  · omega

private theorem powers_injective {x y : List ℕ} (hx : energy x ≤ 272) (hy : energy y ≤ 272)
    (hl : x.length = y.length)
    (hd : dot x (powers y.length) = dot y (powers y.length)) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      obtain ⟨ha,he⟩ := digit hx
      obtain ⟨hb,hf⟩ := digit hy
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.length_cons,powers,dot,dot_mul,one_mul] at hd
      have hab : a = b := by omega
      exact congrArg₂ List.cons hab (ih he hf hl (by omega))

def checkRow (u : List ℕ) : Row :=
  let v := powers u.length
  dot u v :: Cut.mul (-1) v

def radixTest (u : List ℕ) : Cut.Price.Test :=
  if u.length = 36 ∧ energy u ≤ 272 ∧ 25 < support u then
    ⟨checkRow u,Cut.mul (-1) (checkRow u),[]⟩
  else ⟨[-1],[],[]⟩

private theorem test_ok {x : List ℕ} (he : energy x ≤ 272) (hn : support x ≤ 25)
    (hl : x.length = 36) (u : List ℕ) : (radixTest u).impossible x := by
  unfold radixTest
  split
  next h =>
    obtain ⟨hu,hev,hnv⟩ := h
    intro h1 h2 _
    change 0 ≤ dot (1::x) (checkRow u) at h1
    change 0 ≤ dot (1::x) (Cut.mul (-1) (checkRow u)) at h2
    rw [dot_mul] at h2
    simp only [checkRow,dot,dot_mul,Nat.cast_one,mul_one,neg_one_mul] at h1 h2
    have hx : x = u := powers_injective he hev (hl.trans hu.symm) (by omega)
    rw [hx] at hn
    omega
  next =>
    intro h _
    change 0 ≤ dot (1::x) [-1] at h
    cases x <;> simp [dot] at h

theorem radixReject {μ : GridPt → ℕ} {p : Pattern} {u v : Loss}
    (h : Conditions 25 μ p u v) {ts : List (List ℕ)} {ws : List Extra} {cert : Cut.Price.Proof}
    (hc : Cut.Price.run 272 25 (ts.map radixTest) (eqs p u v) (rules p u v ws) cert = true)
    (hd : p.d = 18 := by rfl) : False := by
  have hg := h.energy
  rw [hd] at hg
  change energy (CutGrid.entries μ) ≤ 272 at hg
  apply Cut.Price.run_reject hg h.support (ts:=ts.map radixTest) _ (eqs_ok h)
    (c:=rules p u v ws) _ (p:=cert) hc
  · intro t ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
    exact test_ok hg h.support (by simp [CutGrid.entries,pts]) w
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact cap_ok h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
      exact extra_ok h w

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Eighteen
