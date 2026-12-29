module

public import Erdos699.EightGenusRules
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A uniform second moment test on four parallel lines

Two full lines determine the missing first moment on every other line.
Provided each line lacks at most one root, its missing second moment is
then a square. Clearing the separation of the two reference lines avoids
division throughout the test. -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced.ResidualCheck
open MvPolynomial Twelve SignedMoment CutGrid
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {μ : GridPt → ℕ} {F : Biv} {d : ℕ}

def delta (μ : GridPt → ℕ) (s : Bool) (i j t : ℕ) : ℤ :=
  ((j:ℤ)-t)*moment μ s i + (((t:ℤ)-i)*moment μ s j + ((i:ℤ)-j)*moment μ s t)

def Necessary (d : ℕ) (μ : GridPt → ℕ) : Prop :=
  ∀ s : Bool, ∀ i j : ℕ, mass μ s i = d → mass μ s j = d →
    (∀ t ≤ 3, mass μ s t = d ∨ mass μ s t = d-1) →
    ((j:ℤ)-i)^2 * residualSq μ s +
      delta μ s i j 0 ^ 2 - 3 * delta μ s i j 1 ^ 2 +
      3 * delta μ s i j 2 ^ 2 - delta μ s i j 3 ^ 2 = 0

private theorem interpolate {A B K M N R : ℤ} {i j t : ℤ}
    (h : B + i*K = A*M) (h' : B + j*K = A*N) :
    (j-i) * (B+t*K-A*R) = A * ((j-t)*M + ((t-i)*N + (i-j)*R)) := by
  linear_combination (j-t)*h + (t-i)*h'

private theorem square {A B K : ℤ} {q : ℕ → ℤ} {s : Bool} {i j t : ℕ}
    (hi : B + (i:ℤ)*K = A*moment μ s i) (hj : B + (j:ℤ)*K = A*moment μ s j)
    (h : mass μ s t = d ∨ mass μ s t = d-1)
    (ht : (mass μ s t = d → B + (t:ℤ)*K = A * moment μ s t ∧
        q t = A^2 * sq μ s t) ∧
      (mass μ s t = d-1 → q t = A^2 * sq μ s t +
        (B + (t:ℤ)*K - A*moment μ s t)^2)) :
    ((j:ℤ)-i)^2 * q t = A^2 * (((j:ℤ)-i)^2 * sq μ s t + delta μ s i j t ^ 2) := by
  have hu : q t = A^2 * sq μ s t + (B + (t:ℤ)*K - A*moment μ s t)^2 := by
    rcases h with h|h
    · rw [(ht.1 h).1, (ht.1 h).2, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact ht.2 h
  rw [hu, mul_add, ← mul_pow, interpolate hi hj, mul_pow, delta]
  ring

theorem necessary (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0) :
    Necessary d μ := by
  intro s i j hi hj h
  obtain ⟨A,B,K,q,hA,he,hs⟩ := lifted hf hd hd3 hm s ⟨i,hi⟩
  have hq (t : ℕ) (ht : t ≤ 3) :=
    square (q:=q) ((hs i).1 hi).1 ((hs j).1 hj).1 (h t ht) (hs t)
  apply mul_left_cancel₀ (pow_ne_zero 2 hA)
  unfold residualSq
  linear_combination ((j:ℤ)-i)^2*he - hq 0 (by decide) + 3*hq 1 (by decide)
    - 3*hq 2 (by decide) + hq 3 (by decide)

theorem necessary_flip (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) : Necessary d (CutGrid.flip μ s) := by
  intro b
  simpa only [delta, mass, residualSq, moment, SignedMoment.sq, flip_part] using
    necessary hf hd hd3 hm (dir s b)

end Erdos699.Peaks.Eight.Quint.Geo.Priced.ResidualCheck
