module

public import Erdos699.EightFiltered
public import Erdos699.EightFourthA
public import Erdos699.EightEarlyLastFive
public import Erdos699.EightFollows
public import Erdos699.EightEarlyMiddle
public import Erdos699.EightExclude5130

/-!
# Restricting the eighth column at positions four, five and seven
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine

set_option maxHeartbeats 14000000
set_option maxRecDepth 50000

def narrow : List Quad :=
  remaining.filter fun w => decide (
    w ∉ FourthA.excluded ∧
    w ∉ LastFive.excluded ∧
    w ∉ Follow.excluded ∧
    w ∉ MiddleTwo.excluded ∧
    w ≠ ⟨5,0,3,1⟩ ∧ w ≠ ⟨5,1,3,0⟩)

theorem narrow_length : narrow.length = 150 := by decide +kernel

theorem narrow_cover {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    Quad.pack pos ∈ narrow := by
  refine List.mem_filter.mpr ⟨remaining_cover hij hj hbad ht hd, decide_eq_true ?_⟩
  refine ⟨FourthA.impossible hij hj hbad ht hd,
    LastFive.impossible hij hj hbad ht hd,
    Follow.impossible hij hj hbad ht hd,
    MiddleTwo.impossible hij hj hbad ht hd, ?_, ?_⟩
  · intro hw
    exact no_5031_from_5130 hij hj hbad ht hd (congrArg Quad.a hw) (congrArg Quad.b hw)
      (congrArg Quad.c hw) (congrArg Quad.d hw)
  · intro hw
    exact no_5130 hij hj hbad ht hd (congrArg Quad.a hw) (congrArg Quad.b hw)
      (congrArg Quad.c hw) (congrArg Quad.d hw)

def withoutTwoFour : List Quad :=
  narrow.filter fun w =>
    let l := [w.a,w.b,w.c,w.d]
    decide (2 ∉ l ∧ 4 ∉ l)

theorem withoutTwoFour_exact :
    withoutTwoFour = [⟨3,0,5,1⟩,⟨3,1,5,0⟩] := by decide +kernel

theorem force_two_or_four {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h2 : 2 ∉ [pos 2,pos 3,pos 5,pos 7]) (h4 : 4 ∉ [pos 2,pos 3,pos 5,pos 7]) :
    pos 2 = 3 ∧ pos 5 = 5 ∧
      ((pos 3 = 0 ∧ pos 7 = 1) ∨ (pos 3 = 1 ∧ pos 7 = 0)) := by
  have h : Quad.pack pos ∈ withoutTwoFour :=
    List.mem_filter.mpr ⟨narrow_cover hij hj hbad ht hd,decide_eq_true ⟨h2,h4⟩⟩
  rw [withoutTwoFour_exact] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · exact ⟨congrArg Quad.a h,congrArg Quad.c h,Or.inl ⟨congrArg Quad.b h,congrArg Quad.d h⟩⟩
  · exact ⟨congrArg Quad.a h,congrArg Quad.c h,Or.inr ⟨congrArg Quad.b h,congrArg Quad.d h⟩⟩

end Erdos699.Peaks.Eight
