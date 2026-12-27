module

public import Erdos699.SevenJetDenseWide
public meta import Erdos699.SevenJetDenseCore
public meta import Erdos699.SevenJetRead

/-!
# Taylor blocks at the two translated coordinates

Both variables have origin 8. For the inner coordinate the displacement
is t−8, so the inner evaluation uses the indices (8−t,0).
-/

namespace Erdos699.Peaks.Eight.Symmetric.Nodes
open Erdos699.Seven.Jet
open Lean Elab

@[expose] public section

def row (h r s t : Nat) (a : List Nat) (u : Nat) : Nat :=
  Dense.step (2^((h+1)*r*r)) ((h+1)*r) 0 (8-s) (Dense.compact a h r (8-t) 0) u

def pack (L : List (List Nat)) (h r s t u : Nat) : Nat :=
  L.foldr (row h r s t) u

def wideRow (h r s t : Nat) (a : List Nat) (u : Nat) : Nat :=
  Dense.step ((1:Nat) <<< ((h+1)*r*r)) ((h+1)*r) 0 (8-s)
    (Dense.wideCompact a h r (8-t) 0) u

def widePack (L : List (List Nat)) (h r s t u : Nat) : Nat :=
  L.foldr (wideRow h r s t) u

theorem widePack_eq (L : List (List Nat)) (h r s t u : Nat) :
    widePack L h r s t u = pack L h r s t u := by
  have he : wideRow h r s t = row h r s t := by
    funext a v
    simp only [wideRow, row, Dense.wideCompact, Dense.compact, Nat.shiftLeft_eq, Nat.one_mul]
  simp only [widePack, pack, he]

end

public meta section

elab "symmetricBlock! " L:ident h:num r:num s:num t:num start:num count:num tail:term : term => do
  let grid ← Term.elabTerm L none
  let last ← Term.elabTerm tail (some (mkConst ``Nat))
  let some prev := (← Meta.whnf (← instantiateMVars last)).rawNatLit?
    | throwErrorAt tail "expected the value of the following block"
  let rows ← readTable grid
  let block := (rows.drop start.getNat).take count.getNat
  let f := fun (a : List Nat) (u : Nat) =>
    Dense.step (2^((h.getNat+1)*r.getNat*r.getNat)) ((h.getNat+1)*r.getNat) 0 (8-s.getNat)
      (Dense.compact a h.getNat r.getNat (8-t.getNat) 0) u
  return mkRawNatLit (block.foldr f prev)

end

public section
theorem suffix {L : List (List Nat)} {h r s t start count v u : Nat}
    (next : pack (L.drop (start+count)) h r s t 0 = v)
    (step : pack ((L.drop start).take count) h r s t v = u) :
    pack (L.drop start) h r s t 0 = u := by
  rw [← List.drop_drop] at next
  unfold pack at *
  conv => lhs; arg 3; rw [← List.take_append_drop count (L.drop start)]
  rw [List.foldr_append, next, step]

theorem first {L : List (List Nat)} {h r s t count v u : Nat}
    (next : pack (L.drop count) h r s t 0 = v)
    (step : pack (L.take count) h r s t v = u) :
    pack L h r s t 0 = u := by
  unfold pack at *
  conv => lhs; arg 3; rw [← List.take_append_drop count L]
  rw [List.foldr_append, next, step]

end
end Erdos699.Peaks.Eight.Symmetric.Nodes
