module

public import Erdos699.EightJetSevenApply

/-!
# A whole-row obstruction in degree 172

These eight lower bounds apply at every point of the corresponding row.
No prescribed factorization or exact multiplicity at a single point is
assumed. All 173 line removals take place after reduction modulo seven.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Forced

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def rows172 : Fin 8 → ℕ := ![65,51,41,43,34,22,24,20]

def schedule172 : List Direction :=
  [(0,0),(2,0),(0,0),(2,0),(0,0),(2,0),(0,0),(2,0),
   (0,0),(2,0),(0,0),(2,0),(0,0),(2,0),(0,1),(2,1),
   (0,0),(2,0),(0,1),(2,1),(0,0),(2,0),(0,1),(2,1),
   (0,0),(2,0),(0,1),(2,1),(0,0),(2,0),(0,1),(2,1),
   (0,0),(2,0),(0,1),(2,1),(0,0),(2,0),(0,1),(2,1),
   (0,0),(2,0),(0,1),(2,1),(0,2),(2,2),(0,0),(2,0),
   (0,1),(0,2),(2,1),(2,2),(0,0),(2,0),(0,1),(0,2),
   (2,1),(2,2),(0,0),(2,0),(0,2),(0,1),(2,2),(2,1),
   (0,0),(0,2),(2,0),(2,2),(0,1),(2,1),(0,0),(0,2),
   (2,0),(2,2),(0,1),(2,1),(0,2),(0,0),(2,2),(2,0),
   (1,0),(0,1),(0,3),(0,2),(2,1),(2,3),(2,2),(0,0),
   (2,0),(0,3),(0,1),(0,2),(2,3),(2,1),(2,2),(0,0),
   (0,3),(2,0),(2,3),(0,1),(0,2),(0,3),(1,0),(2,1),
   (2,2),(2,3),(0,0),(2,0),(0,2),(0,1),(0,3),(2,2),
   (2,1),(2,3),(0,0),(2,0),(0,2),(0,3),(0,1),(2,2),
   (2,3),(2,1),(0,0),(0,3),(0,2),(1,3),(1,0),(1,4),
   (1,6),(2,0),(1,3),(2,3),(2,2),(0,0),(0,1),(1,0),
   (1,6),(1,4),(1,3),(2,0),(2,1),(1,0),(1,6),(0,3),
   (0,0),(0,1),(0,2),(1,3),(1,4),(1,0),(1,6),(0,4),
   (1,3),(0,0),(0,3),(0,1),(0,4),(0,2),(1,0),(1,4),
   (1,6),(1,3),(0,0),(0,1),(0,3),(0,4),(0,2),(1,0),
   (1,6),(0,0),(0,1),(0,2),(0,3)]

theorem checked172 :
    passes hit7 schedule172 172 (fun i => rows172 (row (src i))) = true := by
  decide +kernel

/-- Any nonzero curve obeying these eight row minima has degree at least 173. -/
theorem degree173 {K : Type} [Field K] [CharZero K] {F : Plane K} (hf : F ≠ 0)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ rows172 (row i)) : 173 ≤ F.totalDegree := by
  by_contra! hd
  exact hf (vanishing (m:=fun i => rows172 (row i)) checked172 (by omega) hm)

end Erdos699.JetCover.Grid.Seven
