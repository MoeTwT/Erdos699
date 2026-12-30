module

public import Erdos699.EightNeighbor35Third
public import Erdos699.EightNeighbor57Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Factorial weights and the improved rank constants at the larger scale -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.HighScale
open Real Polynomial Nine FourPoint Erdos699.Seven.Analytic
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 2000000000
set_option Elab.async false

private theorem later {P : List Rated} {S r t : ℕ}
    (hp : (P.all fun e => decide (Sharp.ready e S r)) = true) (hrt : r ≤ t) :
    (P.all fun e => decide (Sharp.ready e S t)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq] at hp ⊢
  exact fun e he => ⟨(hp e he).1, (hp e he).2.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrt))⟩

open P27aFloor in
private theorem entropy57 : Sharp.budget pos neg fees4 2400000 100000000000
    (2^1181) 26571 38 (39/50) := by
  obtain ⟨hS, hd, _, _, _, hp, hn, hc, hs, _⟩ := P27aFloor.entropy
  exact ⟨hS, hd, by decide +kernel, by decide, by decide,
    later hp (by decide), later hn (by decide), hc, hs, by decide +kernel⟩

theorem rank57 : PairRank 2345 4676 2979 0 288 26571 81726 :=
  pairRank_of_floor (F:=134) entropy57 P27aFloor.all_powers
    (by decide) (by decide) (by decide +kernel) (by decide)

open Neighbor35RankBFloor in
private theorem entropy35 : Sharp.budget pos neg fees4 1450000 100000000000
    (2^1503) 12752 37 (39/50) := by
  obtain ⟨hS, hd, _, _, _, hp, hn, hc, hs, _⟩ := Neighbor35RankBFloor.entropy
  exact ⟨hS, hd, by decide +kernel, by decide, by decide,
    later hp (by decide), later hn (by decide), hc, hs, by decide +kernel⟩

theorem rank35 : PairRank 2629 2837 4534 0 160 12752 103987 :=
  pairRank_of_floor (F:=193) entropy35 Neighbor35RankBFloor.all_powers
    (by decide) (by decide) (by decide +kernel) (by decide)

end Erdos699.Peaks.Eight.Hk.Neighbors.HighScale
