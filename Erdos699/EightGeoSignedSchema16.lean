module

public import Erdos699.EightGeoSignedMoreRoots
public import Erdos699.EightGeoSignedExtract
public import Erdos699.EightGeoSignedMatrix
public import Erdos699.EightGeoSignedGenusCut

/-!
# Geometric constraints with arbitrary axis deficits in degree sixteen
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo.Sixteen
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

structure Parallel (μ : GridPt → ℕ) (s : Bool) (u : Loss) : Prop where
  totals : ∀ i, i ≤ 3 → mass μ s i + u.atLine i = 16
  origin : u.z = 0 → Axis μ s 16 u.tail
  linear : u.a = 0 → u.b = 0 → u.c = 0 →
    moment μ s 1 + moment μ s 3 = 2*moment μ s 2
  first : u = ⟨1,0,0,0⟩ → -(residualSq μ s) = (r0 μ s)^2
  second : u = ⟨0,1,0,0⟩ → residualSq μ s = 3*(r1 μ s)^2
  pair : u = ⟨0,0,1,1⟩ → residualSq μ s + 3*(r2 μ s)^2 = (r3 μ s)^2

structure Conditions (μ : GridPt → ℕ) (p : Pattern) (u v : Loss) : Prop where
  row : ∀ t, t < 8 → sectionOrder μ t = p.row t
  vert : Vertical μ
  axis : ∀ s, Parallel μ s (sideGap u v s)
  cap : endpointCost μ + u.cost + v.cost ≤ p.w
  energy : Cut.Price.energy (CutGrid.entries μ) ≤ 210
  cross : ∀ s t i, t ∈ ({3,4,6,7} : Finset ℕ) → i ≤ 2 → (t = 7 → 0 < i) →
    (sideGap u v s).z = 0 → (sideGap u v s).atLine i = 0 →
    3 ≤ 3*(μ (7,coord s 7 0) + μ (t,coord s t i)) + μ (7,coord (!s) 7 0)

end Erdos699.Peaks.Eight.Quint.Geo.Sixteen
