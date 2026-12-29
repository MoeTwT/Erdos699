module

public import Erdos699.EightResidualMoments

/-! # Encoding the missing second moment identities as integer rows -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.ResidualCheck
open Cut CutGrid SignedMoment Twelve
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Test where
  q : Row
  a : Row
  b : Row
  c : Row
  d : Row

def test (x : List ℕ) (t : Test) : Bool :=
  decide (dot (1::x) t.q + dot (1::x) t.a ^ 2 - 3 * dot (1::x) t.b ^ 2 +
    3 * dot (1::x) t.c ^ 2 - dot (1::x) t.d ^ 2 = 0)

def difference (s : Bool) (i j t : ℕ) : Row :=
  mix ((j:ℤ)-t) (col s i 1) ((t:ℤ)-i) (col s j 1) ((i:ℤ)-j) (col s t 1)

def build (s : Bool) (i j : ℕ) : Test :=
  ⟨Cut.mul (((j:ℤ)-i)^2) (curv s), difference s i j 0, difference s i j 1,
    difference s i j 2, difference s i j 3⟩

def oneSide (s : Bool) (u : Loss) : List Test :=
  if (List.range 4).all (fun t => decide (u.atLine t ≤ 1)) then
    match (List.range 4).filter (fun t => u.atLine t == 0) with
    | i :: j :: _ => [build s i j]
    | _ => []
  else []

def tests (u v : Loss) : List Test := oneSide false u ++ oneSide true v

def passes (u v : Loss) (x : List ℕ) : Bool := (tests u v).all (test x)

variable {μ : GridPt → ℕ} {p : Pattern} {u v : Loss} {s : Bool} {N d : ℕ}

theorem val_difference (s : Bool) (i j t : ℕ) :
    val μ (difference s i j t) = delta μ s i j t := by
  simp only [difference, val_mix, val_col1, delta]

private theorem build_ok (hne : Necessary d μ) {i j : ℕ}
    (hi : mass μ s i = d) (hj : mass μ s j = d)
    (hh : ∀ t ≤ 3, mass μ s t = d ∨ mass μ s t = d-1) :
    test (CutGrid.entries μ) (build s i j) = true := by
  apply decide_eq_true
  change val μ (Cut.mul (((j:ℤ)-i)^2) (curv s)) +
    val μ (difference s i j 0) ^ 2 - 3 * val μ (difference s i j 1) ^ 2 +
    3 * val μ (difference s i j 2) ^ 2 - val μ (difference s i j 3) ^ 2 = 0
  simp only [val_mul, val_curv, val_difference]
  exact hne s i j hi hj hh

private theorem oneSide_ok (h : Parallel d μ s u) (hne : Necessary d μ) :
    (oneSide s u).all (test (CutGrid.entries μ)) = true := by
  unfold oneSide
  split
  next hh =>
    have hmass (t : ℕ) (ht : t ≤ 3) : mass μ s t = d ∨ mass μ s t = d-1 := by
      have h₁ := of_decide_eq_true (List.all_eq_true.mp hh t (List.mem_range.mpr (by omega)))
      have h₂ := h.totals t ht
      omega
    have full (t : ℕ) (ht : t ∈ (List.range 4).filter (fun i => u.atLine i == 0)) :
        mass μ s t = d := by
      obtain ⟨ht₁,ht₂⟩ := List.mem_filter.mp ht
      have h₁ := List.mem_range.mp ht₁
      have h₂ := eq_of_beq ht₂
      have h₃ := h.totals t (by omega)
      omega
    split
    next i j xs he =>
      have hi := full i (by rw [he]; simp)
      have hj := full j (by rw [he]; simp)
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact build_ok hne hi hj hmass
    next => rfl
  next => rfl

theorem passes_ok (h : Conditions N μ p u v) (hne : Necessary p.d μ) :
    passes u v (CutGrid.entries μ) = true := by
  rw [passes, tests, List.all_append, Bool.and_eq_true]
  exact ⟨oneSide_ok (h.axis false) hne, oneSide_ok (h.axis true) hne⟩

end Erdos699.Peaks.Eight.Quint.Geo.Priced.ResidualCheck
