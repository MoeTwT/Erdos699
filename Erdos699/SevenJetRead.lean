module

public meta import Lean.Elab.Term

/-!
# Reading the terms of a closed interpolation table

This elaborator computes a natural number literal as an intermediate
witness. The statements using it check each equality in the kernel.
-/

public meta section
namespace Erdos699.Seven.Jet
open Lean Elab Meta

private partial def readList {α : Type} (f : Expr → MetaM α) (src : Expr) :
    MetaM (List α) := do
  let mut cur := src
  let mut vals := #[]
  repeat
    let xs ← if cur.isAppOf ``List.cons then pure cur else whnf cur
    if xs.isAppOf ``List.nil then return vals.toList
    unless xs.isAppOfArity ``List.cons 3 do throwError "expected a literal list"
    let x := xs.appFn!.appArg!
    vals := vals.push (← f x)
    cur := xs.appArg!
  return vals.toList

def readTable (grid : Expr) : MetaM (List (List Nat)) := do
  readList (readList fun n => do
    match n.rawNatLit? with
    | some x => return x
    | none => throwError "expected a literal natural number") grid

end Erdos699.Seven.Jet
