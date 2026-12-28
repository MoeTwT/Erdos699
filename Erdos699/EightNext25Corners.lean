module

public import Erdos699.EightNext25Price

/-!
# The 45 new corners at 2 and 5 for order 0413

The six lower bounds are hypotheses in units of 10⁻¹³. Each strict
comparison against a corner is checked by the kernel. The lists are
concatenated in the order in which their rows occur in the box certificate.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.Next25.Rounded
open Nine Nine.Combine

structure Prices (x : Quad) : Prop where
  h0 : 427120000000 ≤ price25 6177 5110 125 34863 x.a x.c
  h1 : 239230000000 ≤ price25 5930 5270 62 35325 x.a x.c
  h2 : 378860000000 ≤ price25 6054 5218 140 34961 x.a x.c
  h3 : 237410000000 ≤ price25 6261 4978 125 34913 x.a x.c
  h4 : 602680000000 ≤ price25 5648 5557 127 35144 x.a x.c
  h5 : 331490000000 ≤ price25 6116 5152 127 34996 x.a x.c

def corners4 : List Quad := [
  ⟨745250,0,760142,0⟩,
  ⟨745500,0,758156,0⟩,
  ⟨745750,0,756742,0⟩,
  ⟨747000,0,752136,0⟩,
  ⟨761763,0,733891,0⟩,
  ⟨770292,0,730179,0⟩]

def corners1 : List Quad := [
  ⟨803761,0,709613,0⟩,
  ⟨806029,0,707748,0⟩,
  ⟨808195,0,706538,0⟩,
  ⟨809690,0,705950,0⟩]

def corners2 : List Quad := [
  ⟨821678,0,698348,0⟩,
  ⟨822458,0,697725,0⟩,
  ⟨823376,0,697046,0⟩]

def corners5 : List Quad := [
  ⟨828668,0,693671,0⟩,
  ⟨829369,0,692917,0⟩,
  ⟨830262,0,692037,0⟩,
  ⟨831313,0,691104,0⟩,
  ⟨832440,0,690210,0⟩,
  ⟨833528,0,689437,0⟩,
  ⟨834475,0,688831,0⟩,
  ⟨835482,0,688247,0⟩,
  ⟨836599,0,687667,0⟩,
  ⟨837749,0,687140,0⟩,
  ⟨838841,0,686701,0⟩,
  ⟨839795,0,686363,0⟩]

def corners0 : List Quad := [
  ⟨840567,0,685684,0⟩,
  ⟨841546,0,684875,0⟩,
  ⟨842723,0,683992,0⟩,
  ⟨844033,0,683112,0⟩,
  ⟨845370,0,682315,0⟩,
  ⟨846613,0,681657,0⟩,
  ⟨847666,0,681157,0⟩,
  ⟨848487,0,680802,0⟩,
  ⟨849083,0,680563,0⟩,
  ⟨849493,0,680408,0⟩,
  ⟨849763,0,680309,0⟩,
  ⟨849936,0,680247,0⟩]

def corners3 : List Quad := [
  ⟨850046,0,680121,0⟩,
  ⟨850193,0,679776,0⟩,
  ⟨850549,0,679003,0⟩,
  ⟨851355,0,677493,0⟩,
  ⟨852954,0,675135,0⟩,
  ⟨855523,0,672370,0⟩,
  ⟨858650,0,670017,0⟩,
  ⟨861419,0,668565,0⟩]

def rows : List Row :=
  corners4.map cornerRow25 ++
  corners1.map cornerRow25 ++
  corners2.map cornerRow25 ++
  corners5.map cornerRow25 ++
  corners0.map cornerRow25 ++
  corners3.map cornerRow25

private theorem append {A B : List Row} {x : Quad}
    (ha : ProductTree.Valid A x) (hb : ProductTree.Valid B x) : ProductTree.Valid (A ++ B) x :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem valid {x : Quad} (h : Prices x) : ProductTree.Valid rows x := by
  unfold rows
  refine append ?_ (price25_corners_valid (ts:=corners3) (by decide) h.h3 (by decide +kernel))
  refine append ?_ (price25_corners_valid (ts:=corners0) (by decide) h.h0 (by decide +kernel))
  refine append ?_ (price25_corners_valid (ts:=corners5) (by decide) h.h5 (by decide +kernel))
  refine append ?_ (price25_corners_valid (ts:=corners2) (by decide) h.h2 (by decide +kernel))
  refine append ?_ (price25_corners_valid (ts:=corners1) (by decide) h.h1 (by decide +kernel))
  exact price25_corners_valid (ts:=corners4) (by decide) h.h4 (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Next25.Rounded
