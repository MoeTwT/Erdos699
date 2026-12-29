module

public import Erdos699.EightGeoSignedMoreRoots
public import Erdos699.EightGeoSignedExtract
public import Erdos699.EightGenusMatrix
import Mathlib.Tactic.LinearCombination

/-!
# Geometric constraints with arbitrary axis deficits in degree at least three
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Priced
open MvPolynomial Finset Twelve SignedMoment CutGrid
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000

structure Loss where
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def Loss.cost (u : Loss) := 35*u.z + 26*u.a + 17*u.b + 9*u.c
def Loss.code (u : Loss) := 1000*u.z + 100*u.a + 10*u.b + u.c
def Loss.tail (u : Loss) : Gap := ⟨u.a,u.b,u.c⟩
def Loss.atLine (u : Loss) : ℕ → ℕ
  | 0 => u.z
  | 1 => u.a
  | 2 => u.b
  | _ => u.c

def sideGap (u v : Loss) (s : Bool) : Loss := if s then v else u

structure Parallel (d : ℕ) (μ : GridPt → ℕ) (s : Bool) (u : Loss) : Prop where
  totals : ∀ i, i ≤ 3 → mass μ s i + u.atLine i = d
  origin : u.z = 0 → Axis μ s d u.tail
  linear : u.a = 0 → u.b = 0 → u.c = 0 →
    moment μ s 1 + moment μ s 3 = 2*moment μ s 2
  first : u = ⟨1,0,0,0⟩ → -(residualSq μ s) = (r0 μ s)^2
  second : u = ⟨0,1,0,0⟩ → residualSq μ s = 3*(r1 μ s)^2
  third : u = ⟨0,0,1,0⟩ → -(residualSq μ s) = 3*(r2 μ s)^2

structure Conditions (N : ℕ) (μ : GridPt → ℕ) (p : Pattern) (u v : Loss) : Prop where
  row : ∀ t, t < 8 → sectionOrder μ t = p.row t
  vert : Vertical μ
  axis : ∀ s, Parallel p.d μ s (sideGap u v s)
  cap : endpointCost μ + u.cost + v.cost ≤ p.w
  energy : Cut.Price.energy (CutGrid.entries μ) ≤ (p.d-1)*(p.d-2)
  support : Cut.Price.support (CutGrid.entries μ) ≤ N
  cross : ∀ s t i, t ∈ ({3,4,6,7} : Finset ℕ) → i ≤ 2 → (t = 7 → 0 < i) →
    (sideGap u v s).z = 0 → (sideGap u v s).atLine i = 0 →
    3 ≤ 3*(μ (7,coord s 7 0) + μ (t,coord s t i)) + μ (7,coord (!s) 7 0)

theorem missing_two {μ : GridPt → ℕ} {F : Biv} {d : ℕ}
    (hf : Prime F) (hd : F.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : ∀ p : GridPt, ∀ e : Exp2, e 0 + e 1 < μ p → (shiftAt (center p) F).coeff e = 0)
    (s : Bool) (a : mass μ s 0 = d) (b : mass μ s 1 = d)
    (c : mass μ s 2 = d-1) (e : mass μ s 3 = d) :
    -(residualSq μ s) = 3*(r2 μ s)^2 := by
  obtain ⟨A,B,K,q,hn,he,h⟩ := lifted hf hd hd3 hm s ⟨0,a⟩
  obtain ⟨h0,hq0⟩ := (h 0).1 a
  obtain ⟨h1,hq1⟩ := (h 1).1 b
  rw [hq0,hq1,(h 2).2 c,((h 3).1 e).2] at he
  have hv : B + (↑(2:ℕ):ℤ)*K - A*moment μ s 2 = A*r2 μ s := by
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h0 h1 ⊢
    unfold r2
    linear_combination 2*h1 - h0
  rw [hv] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  unfold residualSq
  linear_combination -he

end Erdos699.Peaks.Eight.Quint.Geo.Priced
