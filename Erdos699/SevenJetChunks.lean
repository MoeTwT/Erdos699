module

public import Erdos699.SevenJetDenseCore
public meta import Erdos699.SevenJetDenseCore
public meta import Erdos699.SevenJetRead

/-!
# Blocks of consecutive rows in the interpolation test

A literal records the value at a block boundary. The kernel verifies
the recurrence on each block and the two final values agree.
-/

namespace Erdos699.Seven.Jet.Dense
open Lean Elab

public meta section

elab "sevenBlock! " L:ident h:num r:num s:num t:num start:num count:num tail:term : term => do
  let grid ← Term.elabTerm L none
  let last ← Term.elabTerm tail (some (mkConst ``Nat))
  let some prev := (← Meta.whnf (← instantiateMVars last)).rawNatLit?
    | throwErrorAt tail "expected the value of the following block"
  let rows ← readTable grid
  return mkRawNatLit (pack ((rows.drop start.getNat).take count.getNat)
    h.getNat r.getNat s.getNat t.getNat prev)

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
end Erdos699.Seven.Jet.Dense
