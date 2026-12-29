module

public import Erdos699.EightJetResidue

/-!
# A mixed-characteristic line certificate for degree 177

First work on the full triangular grid. The 127 forced lines reduce the
degree to 50. Only now pass to characteristic seven, where the next 25
lines are forced. The residual triple of saturated lines completes the test.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Forced

set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def orders50 : Fin 36 → ℕ :=
  ![15,8,8,3,5,3,12,13,13,12,10,10,9,10,10,0,4,2,2,4,
   0,0,7,12,11,12,7,0,0,3,8,14,14,8,3,0]

private def schedule50 : List Direction :=
  [(1,0),(1,0),(1,0),(1,3),(1,4),(1,6),(1,3),(1,0),
   (1,4),(1,6),(1,3),(0,1),(0,0),(0,3),(1,0),(1,6),
   (1,4),(1,3),(2,1),(2,0),(1,0),(1,6),(1,3),(1,4),
   (2,3)]

private theorem checked50 :
    reaches hit7 25 orders25 schedule50 50 (fun i => orders50 (src i)) = true := by
  decide +kernel

private theorem mod50 (G : Plane (ZMod 7)) (hd : G.totalDegree ≤ 50)
    (hm : ∀ i, G ∈ pointIdeal (pts (ZMod 7) i) ^ orders50 (src i)) : G = 0 := by
  by_contra hG
  obtain ⟨_,hf,hdeg,hjet⟩ := residual distinct incidence checked50 hG hd hm
  exact hf (zero25 hdeg hjet)

variable {K : Type} [Field K] [CharZero K]

theorem zero50 {F : Plane K} (hd : F.totalDegree ≤ 50)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ orders50 i) : F = 0 := by
  let q (i : Fin 34) : Fin 2 → ℕ := ![x (src i),y (src i)]
  have hp (L : Type) [Field L] (i : Fin 34) : (fun z => (q i z : L)) = pts L i := by
    funext z
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> rfl
  refine transfer (L:=ZMod 7) q (fun i => orders50 (src i)) 50 ?_ hd ?_
  · intro G hG hg
    exact mod50 G hG (by simpa only [hp] using hg)
  · intro i
    rw [hp]
    exact hm (src i)

def core : Fin 8 → ℕ := ![65,51,41,44,35,22,25,22]

private def schedule177 : List (Fin 12) :=
  [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,4,1,3,0,4,1,3,
   4,0,3,1,4,3,0,1,4,3,0,1,4,3,0,1,4,3,0,1,4,3,7,6,
   0,4,7,1,3,6,0,4,7,1,3,6,7,4,0,6,3,1,7,6,4,3,0,1,
   7,6,4,3,0,7,1,6,4,9,7,3,8,6,0,1,9,4,7,8,3,6,9,0,
   8,1,4,7,9,3,6,8,0,7,4,9,1,6,3,8,0,7,9,4,1,6,8,3,
   2,0,9,7,1,8,6]

private def incident (l : Fin 12) (i : Fin 36) := decide (hit l i = 1)

private theorem ordinary (K : Type) [Field K] [CharZero K] :
    table (points K) incident := by
  intro l
  obtain ⟨j,k,a,b,s,hjk,hi,he⟩ := line K l
  exact ⟨j,k,a,b,hjk,fun i => by simp [incident,he,hi]⟩

private theorem checked177 :
    reaches incident 50 orders50 schedule177 177 (fun i => core (row i)) = true := by
  decide +kernel

/-- No polynomial of degree at most 177 realizes the maximal row data. -/
theorem zero177 {F : Plane K} (hd : F.totalDegree ≤ 177)
    (hm : ∀ i, F ∈ pointIdeal (points K i) ^ core (row i)) : F = 0 := by
  by_contra hf
  obtain ⟨_,hg,hdeg,hjet⟩ := residual (points_injective K) (ordinary K) checked177 hf hd hm
  exact hg (zero50 hdeg hjet)

end Erdos699.JetCover.Grid.Seven
