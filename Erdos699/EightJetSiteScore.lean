module

public import Erdos699.EightJetCut
public import Erdos699.EightTopScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-! # Applying the score estimate to an explicit list of jet sites -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction
open Finset Peaks.Eight.Quint Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 1100000000

def checkSites (S : Sites) : Bool :=
  S.all (fun u => decide (u.1 ≤ 7 ∧ u.2.1 ≤ 7)) &&
    decide (S.map (fun u => (u.1,u.2.1))).Nodup &&
    decide ((S.map (fun u => u.2.2)).sum ≤ 1000)

theorem checkSites_sound {S : Sites} (h : checkSites S = true) :
    (∀ i z, coords S i z ≤ 7) ∧ Function.Injective (coords S) ∧ (∑ i, orders S i) ≤ 1000 := by
  simp only [checkSites, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb,hi⟩,ht⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i z
    have hu := hb S[i] (List.getElem_mem _)
    fin_cases z
    · exact hu.1
    exact hu.2
  · intro i l e
    apply Fin.ext
    refine (hi.getElem_inj_iff (i:=i.val) (j:=l.val)
      (hi:=by rw [List.length_map]; exact i.isLt)
      (hj:=by rw [List.length_map]; exact l.isLt)).mp ?_
    rw [List.getElem_map, List.getElem_map]
    exact Prod.ext (congrFun e 0) (congrFun e 1)
  rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn] at ht
  exact ht

theorem siteScore {n j : ℕ} (p k : ℕ) [Fact p.Prime] (hp : p ≤ 2^20) (hk : 0 < k)
    (hu : k ≤ 100) (hj : 8 ≤ j) (hjn : j ≤ n) (hn : 2^1100000000 ≤ n)
    (S : Sites) (hc : checkSites S = true)
    (hs : Interpolates (fun i z => (coords S i z : ZMod p)) (orders S) (k+1))
    {f g : Plane (ZMod p)} (hf : f ∈ space (ZMod p) (k+1))
    (hm : ∀ i, f ∈ pointIdeal (fun z => (coords S i z : ZMod p)) ^ orders S i)
    (hg : g ∈ space (ZMod p) (k+1))
    (hm' : ∀ i, g ∈ pointIdeal (fun z => (coords S i z : ZMod p)) ^ orders S i)
    (hpair : PrimePair (highest k f) (highest k g)) :
    (S.map (fun u => u.2.2 * TwentyThree.score n j (u.1,u.2.1))).sum ≤ 1000000*k + 1827 := by
  obtain ⟨ha,hi,ht⟩ := checkSites_sound hc
  rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  exact score_cap hp hk hu hj hjn hn (coords S) (orders S) ha hi ht hs hf hm hg hm' hpair

end Erdos699.JetCover.LineReduction
