module

public import Erdos699.EightNarrow
public import Erdos699.EightExclude3051
public import Erdos699.EightFourthB
public import Erdos699.EightEarlyLater
public import Erdos699.EightSplit25s

/-!
# The only remaining assignment avoiding both positions two and four
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

def surviving : List Quad :=
  narrow.filter fun w => decide (
    w ∉ FourthB.excluded ∧
    w ∉ Later.excluded ∧
    w ∉ Split25.excluded ∧
    w ≠ ⟨3,0,5,1⟩)

theorem surviving_length : surviving.length = 139 := by decide +kernel

theorem surviving_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ surviving := by
  refine List.mem_filter.mpr ⟨narrow_cover hij hj hbad ht hd, decide_eq_true ?_⟩
  refine ⟨FourthB.impossible hij hj hbad ht hd,
    Later.impossible hij hj hbad ht hd,
    Split25.impossible hij hj hbad ht hd, ?_⟩
  intro h
  exact no_3051 hij hj hbad ht hd (congrArg Quad.a h) (congrArg Quad.b h)
    (congrArg Quad.c h) (congrArg Quad.d h)

theorem only_3150 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : 2 ∉ [pos 2,pos 3,pos 5,pos 7]) (h4 : 4 ∉ [pos 2,pos 3,pos 5,pos 7]) :
    Quad.pack pos = ⟨3,1,5,0⟩ := by
  obtain ⟨ha,hc,h⟩ := force_two_or_four hij hj hbad ht hd h2 h4
  rcases h with ⟨hb,hd'⟩ | ⟨hb,hd'⟩
  · exact (no_3051 hij hj hbad ht hd ha hb hc hd').elim
  · simp only [Quad.pack, ha, hb, hc, hd']

end Erdos699.Peaks.Eight
