module

public import Erdos699.EightJetCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-! # A finite check for the exceptional powers in a line schedule -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction

set_option Elab.async false
set_option maxHeartbeats 1600000
open MvPolynomial

namespace Schedule

def meets (p s : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
  if s < 8 then r.2.1 % p == s % 8 % p else
  if s < 16 then r.1 % p == (r.2.1 + s % 8) % p else r.1 % p == s % 8 % p

def weight (p s : ℕ) (r : ℕ × ℕ × ℕ) : ℕ :=
  if meets p s r then r.2.2 else 0

def lower (p s : ℕ) (r : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (r.1, r.2.1, if meets p s r then r.2.2 - 1 else r.2.2)

def steps (p d : ℕ) (req : List (ℕ × ℕ)) : List ℕ → Sites → ℕ → Bool
  | [], T, _ => T.all fun r => r.2.2 == 0
  | s :: ss, T, i =>
      ((List.range (T.map (weight p s)).sum).all fun q =>
        decide (i + q ≤ d) || req.contains (i,q)) &&
      steps p d req ss (T.map (lower p s)) (i+1)

def residues (p : ℕ) (S : Sites) : List (ℕ × ℕ) :=
  S.map (fun r => (r.1 % p,r.2.1 % p))

variable (p : ℕ) [Fact p.Prime] (S : Sites)

private def pts (i : Fin S.length) (j : Fin 2) : ZMod p := coords S i j

private def state (b : Fin S.length → ℕ) : Sites :=
  List.ofFn (fun i => (S[i].1,S[i].2.1,b i))

private theorem correct (s : ℕ) (b : Fin S.length → ℕ) (i : Fin S.length) :
    meets p s (S[i].1,S[i].2.1,b i) = true ↔ (cut p s).hit (pts p S i) := by
  by_cases h : s < 8
  · simp [meets, cut, h, Line.hit, pts, coords, ZMod.natCast_eq_natCast_iff']
  by_cases h' : s < 16
  · simp [meets, cut, h, h', Line.hit, pts, coords, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff']
  simp [meets, cut, h, h', Line.hit, pts, coords, ZMod.natCast_eq_natCast_iff']

private theorem weight_eq (s : ℕ) (b : Fin S.length → ℕ) :
    ((state S b).map (weight p s)).sum = (cut p s).mass (pts p S) b := by
  rw [state, List.map_ofFn, Fin.sum_ofFn]
  simp only [Line.mass, Function.comp_apply, weight, correct]

private theorem lower_eq (s : ℕ) (b : Fin S.length → ℕ) :
    (state S b).map (lower p s) = state S ((cut p s).rest (pts p S) b) := by
  rw [state, List.map_ofFn, state]
  congr 1
  funext i
  simp only [Function.comp_apply, lower, correct, Line.rest]

private theorem init : state S (orders S) = S := by
  change List.ofFn S.get = S
  exact List.ofFn_get S

private theorem inj (h : (residues p S).Nodup) : Function.Injective (pts p S) := by
  have he : residues p S =
      List.ofFn (fun i : Fin S.length => (S[i].1 % p, S[i].2.1 % p)) := by
    exact (List.ofFn_getElem_eq_map S (fun r => (r.1 % p,r.2.1 % p))).symm
  rw [he, List.nodup_ofFn] at h
  intro i j e
  apply h
  exact Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ p).mp (congrFun e 0))
    ((ZMod.natCast_eq_natCast_iff' _ _ p).mp (congrFun e 1))

private theorem covers (d : ℕ) (req : List (ℕ × ℕ)) (ls pre : List ℕ)
    (b : Fin S.length → ℕ)
    (h : steps p d req ls (state S b) pre.length = true)
    (hr : ∀ z ∈ req, expr p (pre ++ ls) z.1 z.2 ∈ represented (pts p S) (orders S) d) :
    Covers (pts p S) (orders S) d (ls.map (cut p)) b
      (pre.map (fun s => (cut p s).eqn)).prod pre.length := by
  induction ls generalizing pre b with
  | nil =>
    rw [steps, List.all_eq_true] at h
    intro i
    have hm : (S[i].1,S[i].2.1,b i) ∈ state S b :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    exact eq_of_beq (h _ hm)
  | cons s ls ih =>
    rw [steps, Bool.and_eq_true, List.all_eq_true, weight_eq, lower_eq] at h
    rw [List.map_cons, Covers]
    constructor
    · intro q hq hd
      have hmem : (pre.length,q) ∈ req := by
        have hu := h.1 q (List.mem_range.mpr hq)
        simpa [Nat.not_le.mpr hd] using hu
      have hw := hr _ hmem
      simpa only [expr, List.take_append_length, List.getD_append_right _ _ _ _ le_rfl,
        Nat.sub_self, List.getD_cons_zero] using hw
    · have hi := ih (pre ++ [s]) ((cut p s).rest (pts p S) b)
        (by simpa using h.2) (by simpa using hr)
      simpa using hi

end Schedule

open Schedule

def checkSchedule (p d : ℕ) (S : Sites) (ls : List ℕ) (req : List (ℕ × ℕ)) : Bool :=
  decide (residues p S).Nodup && steps p d req ls S 0

theorem scheduled (p d : ℕ) [Fact p.Prime] (S : Sites) (ls : List ℕ) (req : List (ℕ × ℕ))
    (h : checkSchedule p d S ls req = true)
    (hr : ∀ z ∈ req, expr p ls z.1 z.2 ∈
      represented (fun i j => (coords S i j : ZMod p)) (orders S) d) :
    Interpolates (fun i j => (coords S i j : ZMod p)) (orders S) (d+1) := by
  rw [checkSchedule, Bool.and_eq_true, decide_eq_true_eq] at h
  apply interpolates _ _ _ (Schedule.inj p S h.1) (ls.map (cut p))
  exact Schedule.covers p S d req ls [] (orders S) (by rw [Schedule.init]; exact h.2) hr

end Erdos699.JetCover.LineReduction
