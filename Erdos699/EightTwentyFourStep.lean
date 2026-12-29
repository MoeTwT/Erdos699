module

public import Erdos699.EightTwentyFourRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Combining prescribed orders on disjoint sets of marks

The scale factor forty accommodates choosing the largest weights among
four, five, eight or ten marks without division or rounding.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFour
open Finset Solo ShortSpan TwentyThree

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000000000

def jet (m : ℕ) := m * (m + 1) / 2

def Step (S : Finset GridPt) (w : GridPt → ℕ) (c z : ℕ) : Prop :=
  ∃ m : GridPt → ℕ, (∑ p ∈ S, jet (m p)) ≤ c ∧ z ≤ 40 * (∑ p ∈ S, m p * w p)

namespace Step
variable {S T : Finset GridPt} {w : GridPt → ℕ} {c z c' z' : ℕ}

theorem union (h : Step S w c z) (h' : Step T w c' z') (hd : Disjoint S T) :
    Step (S ∪ T) w (c + c') (z + z') := by
  obtain ⟨m,hm,hw⟩ := h
  obtain ⟨r,hr,hr'⟩ := h'
  let f := fun p => if p ∈ S then m p else r p
  have split (g : GridPt → ℕ → ℕ) :
      (∑ p ∈ S ∪ T, g p (f p)) = (∑ p ∈ S, g p (m p)) + ∑ p ∈ T, g p (r p) := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun p hp => by simp [f,hp])
      (sum_congr rfl fun p hp => by simp [f,show p ∉ S from fun h => disjoint_left.mp hd h hp])
  refine ⟨f,?_,?_⟩
  · rw [split (fun _ u => jet u)]
    exact Nat.add_le_add hm hr
  rw [split (fun p u => u*w p),Nat.mul_add]
  exact Nat.add_le_add hw hr'

theorem const (w : GridPt → ℕ) (b : ℕ) {k : ℕ} (hc : S.card = k) :
    Step S w (k * jet b) (40*b*massOf w S) := by
  refine ⟨fun _ => b, ?_, ?_⟩
  · rw [sum_const, smul_eq_mul,hc]
  rw [← mul_sum, ← Nat.mul_assoc]

theorem raiseSet (w : GridPt → ℕ) (b : ℕ) {k l : ℕ} (hc : S.card = k)
    (ht : T ⊆ S) (hl : T.card = l) :
    Step S w ((k-l)*jet b + l*jet (b+1))
      (40*b*massOf w S + 40*massOf w T) := by
  have h := (const w b (show (S \ T).card = k-l by rw [card_sdiff_of_subset ht,hc,hl])).union
    (const w (b+1) hl) (disjoint_sdiff_self_left)
  rw [sdiff_union_of_subset ht] at h
  have e : 40*b*massOf w (S \ T) + 40*(b+1)*massOf w T =
      40*b*massOf w S + 40*massOf w T := by
    rw [show massOf w S = massOf w (S \ T) + massOf w T from (sum_sdiff ht).symm]
    ring
  rwa [e] at h

theorem raise (w : GridPt → ℕ) (b l u : ℕ) {k : ℕ} (hc : S.card = k)
    (hl : l ≤ k) (hk : 0 < k) (hu : k*u = 40*l) :
    Step S w ((k-l)*jet b + l*jet (b+1)) ((40*b+u)*massOf w S) := by
  obtain ⟨T,ht,htc,htw⟩ := top_subset w (S:=S) (hc.symm ▸ hl : l ≤ S.card)
  obtain ⟨m,hm,hw⟩ := raiseSet w b hc ht htc
  have h : u*massOf w S ≤ 40*massOf w T := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← Nat.mul_assoc,hu,Nat.mul_assoc,Nat.mul_left_comm k 40]
    rw [hc] at htw
    exact Nat.mul_le_mul_left 40 htw
  refine ⟨m,hm,?_⟩
  rw [Nat.add_mul]
  exact (Nat.add_le_add_left h _).trans hw

theorem drop (w : GridPt → ℕ) (b : ℕ) {k : ℕ} (hc : S.card = k) {p : GridPt} (hp : p ∈ S) :
    Step S w ((k-1)*jet (b+1) + jet b) (40*(b+1)*massOf w S - 40*w p) := by
  have h := (const w (b+1) (show (S.erase p).card = k-1 by rw [card_erase_of_mem hp,hc])).union
    (const w b (show ({p} : Finset GridPt).card = 1 from card_singleton p))
    (by simp)
  rw [union_singleton,insert_erase hp,one_mul] at h
  have e : 40*(b+1)*massOf w (S.erase p) + 40*b*massOf w {p} =
      40*(b+1)*massOf w S - 40*w p := by
    apply Eq.symm
    apply Nat.sub_eq_of_eq_add
    rw [show massOf w S = massOf w (S.erase p) + w p from (sum_erase_add _ _ hp).symm,
      show massOf w {p} = w p from sum_singleton _ _]
    ring
  rwa [e] at h

theorem interior {I : Finset GridPt} (w : GridPt → ℕ) (hc : S.card = 15)
    (hi : I ⊆ S) (hk : I.card ≤ 8) :
    Step S w 118 (120*massOf w S + 35*massOf w I) := by
  obtain ⟨U,hu,he,hw⟩ := top_subset w (show min 7 I.card ≤ I.card from min_le_right _ _)
  have hh : 35*massOf w I ≤ 40*massOf w U := by
    by_cases h : 7 ≤ I.card
    · rw [min_eq_left h] at hw
      have := hw.trans (Nat.mul_le_mul_right _ hk)
      unfold massOf
      omega
    have h' : U = I := eq_of_subset_of_card_le hu (by rw [he,min_eq_right (by omega)])
    rw [h']
    omega
  obtain ⟨m,hm,hz⟩ := raiseSet w 3 hc (hu.trans hi) he
  refine ⟨m,?_,(Nat.add_le_add_left hh _).trans hz⟩
  change (∑ p ∈ S, jet (m p)) ≤ (15-min 7 I.card)*6+min 7 I.card*10 at hm
  omega

end Step
end Erdos699.Peaks.Eight.Quint.TwentyFour
