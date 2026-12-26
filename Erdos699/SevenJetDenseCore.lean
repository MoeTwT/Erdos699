module

/-!
# Compact Horner evaluation for the Taylor test

Row coefficients are first evaluated with consecutive base-two blocks.
After adding a bias, the blocks can be spaced farther apart by shifts.
Only the outer evaluation needs to work at the full precision.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Dense

def step (m k a b c u : Nat) := (((u <<< k) + a*u - b*u) + c) &&& (m-1)

def digits (h : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digits h f n + (f n <<< (h*n))

def spread (h k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, z => z
  | n+2, z =>
    let m := (n+2)/2
    let lo := spread h k m (z &&& (2^(h*m)-1))
    let hi := spread h k (n+2-m) (z >>> (h*m))
    lo + (hi <<< (k*m))
termination_by n _ => n
decreasing_by all_goals simp_wf <;> omega

def compact (a : List Nat) (h r s t : Nat) : Nat :=
  let z := h+1
  let k := z*(r+1)
  let p := 2^(z*r)
  let m := 2^(z*r*r)
  let v := a.foldr (step p z (t-s) (s-t)) 0
  let w := (v + digits z (fun _ => 2^h) r) &&& (p-1)
  spread z k r w + m - digits k (fun _ => 2^h) r

def row (h r s t : Nat) (a : List Nat) (u : Nat) : Nat :=
  step (2^((h+1)*r*r)) ((h+1)*r) 0 (8-s) (compact a h r s t) u

def pack (L : List (List Nat)) (h r s t u : Nat) : Nat :=
  L.foldr (row h r s t) u

end Erdos699.Seven.Jet.Dense
