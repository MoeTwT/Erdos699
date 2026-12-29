module

public import Erdos699.EightGenusRules
import Mathlib.Data.List.GetD

/-!
# Enforcing the support bound when every multiplicity is determined

The genus bound puts each multiplicity below 32. Thus two inequalities
on the base-32 expansions can certify the full vector at a terminal node
and allow us to compare the exact support with an arbitrary upper bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.Base32
open Cut Cut.Price CutGrid
set_option Elab.async false
set_option maxHeartbeats 2000000

def powers : ℕ → Row
  | 0 => []
  | k+1 => 1 :: Cut.mul 32 (powers k)

private theorem digit {a : ℕ} {x : List ℕ} (he : energy (a::x) ≤ 991) :
    a < 32 ∧ energy x ≤ 991 := by
  have hh : a*(a-1) + energy x ≤ 991 := he
  constructor
  · by_contra! ha
    have h := Nat.mul_le_mul ha (show 31 ≤ a-1 by omega)
    omega
  · omega

private theorem powers_injective {x y : List ℕ} (hx : energy x ≤ 991) (hy : energy y ≤ 991)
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

def radixTest (N : ℕ) (u : List ℕ) : Cut.Price.Test :=
  if u.length = 36 ∧ energy u ≤ 991 ∧ N < support u then
    ⟨checkRow u,Cut.mul (-1) (checkRow u),[]⟩
  else ⟨[-1],[],[]⟩

private theorem test_ok {N : ℕ} {x : List ℕ} (he : energy x ≤ 991) (hn : support x ≤ N)
    (hl : x.length = 36) (u : List ℕ) : (radixTest N u).impossible x := by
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

theorem radixReject {N : ℕ} {μ : GridPt → ℕ} {p : Pattern} {u v : Loss}
    (h : Conditions N μ p u v) {ts : List (List ℕ)} {ws : List Extra} {cert : Cut.Price.Proof}
    (hc : Cut.Price.run ((p.d-1)*(p.d-2)) N (ts.map (radixTest N)) (eqs p u v) (rules p u v ws) cert = true)
    (hd : (p.d-1)*(p.d-2) ≤ 991 := by decide) : False := by
  apply Cut.Price.run_reject h.energy h.support (ts:=ts.map (radixTest N)) _ (eqs_ok h)
    (c:=rules p u v ws) _ (p:=cert) hc
  · intro t ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
    exact test_ok (h.energy.trans hd) h.support (by simp [CutGrid.entries,pts]) w
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact cap_ok h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
      exact extra_ok h w

end Erdos699.Peaks.Eight.Quint.Geo.Priced.Base32
