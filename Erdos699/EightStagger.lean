module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range

/-!
# Covering the three differences of complementary pair sums

The first coordinate uses a grid of step 241168. Each step in either
other coordinate offsets that grid by half a step. When ordinary rounding
has too much total error, moving the larger of the two lateral errors
to its next grid point gives a better combined bound.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Stagger

set_option maxHeartbeats 2400000

def err (x y : ℕ) := ((x : ℤ) - y).natAbs

def side (j : ℕ) := 180876*j+90438
def center (i j k : ℕ) := 241168*i+120584*((j+k)%2)

def good (x y z : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 10 ∧
  err x (center t.1 t.2.1 t.2.2) ≤ 120584 ∧
  err y (side t.2.1) ≤ 120584 ∧ err z (side t.2.2) ≤ 120584 ∧
  err x (center t.1 t.2.1 t.2.2) + err y (side t.2.1) + err z (side t.2.2) ≤ 241168

private theorem lateral {y m : ℕ} (hl : 30146 ≤ y) (hr : y ≤ 180876*m-30146) :
    ∃ j : ℕ, j < m ∧ err y (side j) ≤ 90438 ∧
    (60292 < err y (side j) → ∃ j' : ℕ, j' < m ∧ (j'+1 = j ∨ j+1 = j') ∧
      err y (side j) + err y (side j') = 180876) := by
  let j := y / 180876
  have h : 180876*j ≤ y ∧ y < 180876*j + 180876 := by unfold j; omega
  refine ⟨j, by omega, ?_, ?_⟩
  · unfold err side
    omega
  · intro he
    unfold err side at *
    by_cases hy : y ≤ 180876*j + 90438
    · exact ⟨j-1, by omega, by omega, by omega⟩
    · exact ⟨j+1, by omega, by omega, by omega⟩

private theorem main_axis {x : ℕ} (hx : x ≤ 2033088) (j k : ℕ) :
    ∃ i : ℕ, i < 9 ∧ err x (center i j k) ≤ 120584 ∧
    ∀ j' k', (j'+k')%2 ≠ (j+k)%2 → ∃ i' : ℕ, i' < 9 ∧
      err x (center i j k) + err x (center i' j' k') = 120584 := by
  let r := x / 241168
  let s := (x+120584)/241168
  have hr : 241168*r ≤ x ∧ x < 241168*r+241168 := by unfold r; omega
  have hs : 241168*s ≤ x+120584 ∧ x+120584 < 241168*s+241168 := by unfold s; omega
  unfold err center
  by_cases h : (j+k)%2 = 0
  · refine ⟨s, by omega, by omega, ?_⟩
    intro j' k' ht
    exact ⟨r, by omega, by omega⟩
  · refine ⟨r, by omega, by omega, ?_⟩
    intro j' k' ht
    exact ⟨s, by omega, by omega⟩

theorem cover {x y z : ℕ} (hx : x ≤ 2033088) (hy : 50438 ≤ y) (hy' : y ≤ 1572310)
    (hz : 90438 ≤ z) (hz' : z ≤ 1675342) : ∃ t, good x y z t := by
  obtain ⟨j,hj,hv,hj'⟩ := lateral (m:=9) (y:=y) (by omega) (by omega)
  obtain ⟨k,hk,hw,hk'⟩ := lateral (m:=10) (y:=z) (by omega) (by omega)
  obtain ⟨i,hi,hu,hi'⟩ := main_axis hx j k
  by_cases h : err x (center i j k) + err y (side j) + err z (side k) ≤ 241168
  · exact ⟨(i,j,k),hi,hj,hk,hu,by dsimp only; omega,by dsimp only; omega,h⟩
  by_cases hvw : err z (side k) ≤ err y (side j)
  · obtain ⟨j',hj0,hj1,hj2⟩ := hj' (by omega)
    obtain ⟨i',hi0,hi1⟩ := hi' j' k (by omega)
    exact ⟨(i',j',k),hi0,hj0,hk,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩
  · obtain ⟨k',hk0,hk1,hk2⟩ := hk' (by omega)
    obtain ⟨i',hi0,hi1⟩ := hi' j k' (by omega)
    exact ⟨(i',j,k'),hi0,hj,hk0,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega⟩

end Erdos699.Peaks.Eight.Stagger
