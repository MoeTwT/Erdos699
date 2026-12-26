module

public meta import Lean.Elab.Term

/-!
# Literal coefficient tables

The term elaborator reads one space-separated line per polynomial row.
Only natural number literals and the two list constructors occur in the
result supplied to the kernel. All bounds and polynomial identities are
proved separately for this literal table.
-/

public meta section
namespace Erdos699.Seven.Jet

open Lean Elab

private def literalList (type : Expr) (xs : Array Expr) : Expr :=
  let nil := mkApp (mkConst ``List.nil [.zero]) type
  let cons := mkApp (mkConst ``List.cons [.zero]) type
  xs.foldr (fun x tail => mkApp2 cons x tail) nil

elab "sevenRows! " "[" rows:str,* "]" : term => do
  let ty := mkConst ``Nat
  let mut table := #[]
  for row in rows.getElems do
    let mut coeffs := #[]
    for token in row.getString.splitOn " " do
      let some n := token.toNat? | throwErrorAt row "expected a natural number"
      coeffs := coeffs.push (mkRawNatLit n)
    table := table.push (literalList ty coeffs)
  return literalList (mkApp (mkConst ``List [.zero]) ty) table

end Erdos699.Seven.Jet
