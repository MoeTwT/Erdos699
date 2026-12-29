module

public import Erdos699.EightAllFour
public import Erdos699.EightEighteenFree25
public import Erdos699.EightFree18At25
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced orders on the eight rows

To place a total order m on q points, put the quotient on all of them
and distribute the remainder to the heaviest points. Multiplying the
score by 840 keeps all averages on rows of length at most eight exact.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000000

structure Rows where
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  r7 : ℕ
deriving DecidableEq, Repr

variable {n j : ℕ}

def counts (n j : ℕ) : Rows :=
  ⟨(rowPoints n j 0).card,
   (rowPoints n j 1).card,
   (rowPoints n j 2).card,
   (rowPoints n j 3).card,
   (rowPoints n j 4).card,
   (rowPoints n j 5).card,
   (rowPoints n j 6).card,
   (rowPoints n j 7).card⟩

def cost (q m : ℕ) : ℕ :=
  let b := m / q
  q * (b*(b+1)/2) + m%q*(b+1)

def rate (q m : ℕ) := 840*m/q

def credit (i q m : ℕ) := rate q m * (999990 - 2000*(i+1-q))

def Block (w : GridPt → ℕ) (S : Finset GridPt) (c u p : ℕ) : Prop :=
  ∃ z, Pick w S c z ∧ u ≤ 840*z + p

theorem Block.join {w : GridPt → ℕ} {S T : Finset GridPt} {c u p d v r : ℕ}
    (h : Block w S c u p) (g : Block w T d v r) (hd : Disjoint S T) :
    Block w (S ∪ T) (c+d) (u+v) (p+r) := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := g
  exact ⟨a+b,ha.join hb hd,by omega⟩

theorem place {i q x : ℕ} (m : ℕ) (hq : (rowPoints n j i).card = q)
    (hpos : 0 < q) (hu : q ≤ 8)
    (hp : 1000000 + 2000*q ≤ x + axisRow n j i + 2000*(i+1)+10) :
    Block (score n j) (rowPoints n j i) (cost q m) (credit i q m) (rate q m * x) := by
  have hd : q ∣ 840 :=
    (by decide +kernel : ∀ k ∈ range 9, 0 < k → k ∣ 840)
      q (mem_range.mpr (by omega)) hpos
  have he : q * rate q m = 840*m := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hd _)
  obtain ⟨z,hz,hm⟩ := Pick.raise (score n j) (m/q) (m%q) hq (Nat.mod_lt _ hpos).le
  rw [Nat.div_add_mod] at hm
  have h : rate q m * axisRow n j i ≤ 840*z := by
    apply le_of_mul_le_mul_left _ hpos
    rw [← mul_assoc,he,mul_assoc,mul_left_comm q]
    exact Nat.mul_le_mul_left _ hm
  refine ⟨z,hz,?_⟩
  have hc : 999990 - 2000*(i+1-q) ≤ x + axisRow n j i := by omega
  have hh := Nat.mul_le_mul_left (rate q m) hc
  rw [mul_add] at hh
  exact hh.trans (by omega)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Balance
