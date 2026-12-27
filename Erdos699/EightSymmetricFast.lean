module

public import Erdos699.EightSymmetricChunks
public import Erdos699.EightSymmetricHorner
public meta import Erdos699.SevenJetDenseCore
public meta import Erdos699.SevenJetRead

/-!
# Balanced repetition of the bias in a Taylor block

A fixed bias is repeated in equally spaced digits before unpacking each row.
Splitting the count in half keeps the intermediate integers small.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Symmetric.Nodes
open Erdos699.Seven.Jet

def copies (k b : Nat) : Nat → Nat
  | 0 => 0
  | 1 => b
  | n+2 =>
    let m := (n+2)/2
    copies k b m + (copies k b (n+2-m) <<< (k*m))
termination_by n => n
decreasing_by all_goals omega

private theorem digits_add (k b i j : Nat) :
    Dense.digits k (fun _ => b) (i+j) = Dense.digits k (fun _ => b) i +
      (Dense.digits k (fun _ => b) j <<< (k*i)) := by
  induction j with
  | zero => simp [Dense.digits, Nat.shiftLeft_eq]
  | succ j ih =>
    change Dense.digits k (fun _ => b) (i+j) + (b <<< (k*(i+j))) =
      Dense.digits k (fun _ => b) i +
        ((Dense.digits k (fun _ => b) j + (b <<< (k*j))) <<< (k*i))
    rw [ih]
    simp only [Nat.shiftLeft_eq, mul_add, pow_add]
    ring

private theorem copies_eq (k b n : Nat) : copies k b n = Dense.digits k (fun _ => b) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [copies, Dense.digits]
    | 1 => simp [copies, Dense.digits, Nat.shiftLeft_eq]
    | n+2 =>
      rw [copies]
      dsimp only
      rw [ih _ (show (n+2)/2 < n+2 by omega),
        ih _ (show n+2-(n+2)/2 < n+2 by omega), ← digits_add,
        Nat.add_sub_of_le (show (n+2)/2 ≤ n+2 by omega)]

def fastCompact (a : List Nat) (h r t : Nat) : Nat :=
  let z := h+1
  let k := z*(r+1)
  let p := 2^(z*r)
  let m := (1 : Nat) <<< (z*r*r)
  let v := a.foldr (Dense.step p z 0 (8-t)) 0
  let w := (v + copies z (2^h) r) &&& (p-1)
  Dense.spread z k r w + m - copies k (2^h) r

def fastRow (h r s t : Nat) (a : List Nat) (u : Nat) : Nat :=
  Dense.step ((1:Nat) <<< ((h+1)*r*r)) ((h+1)*r) 0 (8-s) (fastCompact a h r t) u

def fastPack (L : List (List Nat)) (h r s t u : Nat) : Nat :=
  L.foldr (fastRow h r s t) u

theorem fastPack_eq (L : List (List Nat)) (h r s t u : Nat) :
    fastPack L h r s t u = pack L h r s t u := by
  have he : fastRow h r s t = wideRow h r s t := by
    funext a u
    simp only [fastRow, wideRow, fastCompact, Dense.wideCompact, copies_eq,
      Nat.zero_sub, Nat.sub_zero]
  rw [← widePack_eq]
  simp only [fastPack, widePack, he]

end Erdos699.Peaks.Eight.Symmetric.Nodes

end

namespace Erdos699.Peaks.Eight.Symmetric.Nodes
open Erdos699.Seven.Jet
open Lean Elab

public meta section

/-- Obtain the next literal with both fixed biases precomputed.
The kernel checks each block using the equivalent balanced expressions. -/
elab "fastBlock! " L:ident h:num r:num s:num t:num start:num count:num tail:term : term => do
  let grid ← Term.elabTerm L none
  let last ← Term.elabTerm tail (some (mkConst ``Nat))
  let some prev := (← Meta.whnf (← instantiateMVars last)).rawNatLit?
    | throwErrorAt tail "expected the value of the following block"
  let rows ← readTable grid
  let block := (rows.drop start.getNat).take count.getNat
  let z := h.getNat + 1
  let k := z * (r.getNat+1)
  let p := (1 : Nat) <<< (z*r.getNat)
  let m := (1 : Nat) <<< (z*r.getNat*r.getNat)
  let low := Dense.digits z (fun _ => (1:Nat) <<< h.getNat) r.getNat
  let high := Dense.digits k (fun _ => (1:Nat) <<< h.getNat) r.getNat
  let f := fun (a : List Nat) (u : Nat) =>
    let v := a.foldr (Dense.step p z 0 (8-t.getNat)) 0
    let w := (v + low) &&& (p-1)
    let c := Dense.spread z k r.getNat w + m - high
    Dense.step m (z*r.getNat) 0 (8-s.getNat) c u
  return mkRawNatLit (block.foldr f prev)

end
end Erdos699.Peaks.Eight.Symmetric.Nodes
