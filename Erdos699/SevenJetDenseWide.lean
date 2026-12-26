module

public import Erdos699.SevenJetDenseCore

/-!
# Powers of two for the largest interpolation orders

An explicit shift has a sharper size estimate in the kernel than general
natural number exponentiation. The arithmetic expressions are equal.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Dense

def wideCompact (a : List Nat) (h r s t : Nat) : Nat :=
  let z := h+1
  let k := z*(r+1)
  let p := 2^(z*r)
  let m := (1 : Nat) <<< (z*r*r)
  let v := a.foldr (step p z (t-s) (s-t)) 0
  let w := (v + digits z (fun _ => 2^h) r) &&& (p-1)
  spread z k r w + m - digits k (fun _ => 2^h) r

def wideRow (h r s t : Nat) (a : List Nat) (u : Nat) : Nat :=
  step ((1:Nat) <<< ((h+1)*r*r)) ((h+1)*r) 0 (8-s) (wideCompact a h r s t) u

def widePack (L : List (List Nat)) (h r s t u : Nat) : Nat :=
  L.foldr (wideRow h r s t) u

theorem widePack_eq (L : List (List Nat)) (h r s t u : Nat) :
    widePack L h r s t u = pack L h r s t u := by
  have he : wideRow h r s t = row h r s t := by
    funext a v
    simp only [wideRow, row, wideCompact, compact, Nat.shiftLeft_eq, Nat.one_mul]
  simp only [widePack, pack, he]

end Erdos699.Seven.Jet.Dense
