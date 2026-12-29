module

public import Erdos699.EightJetCut
public import Erdos699.EightJetData

/-!
# Checking the exceptional powers in a line schedule

Each exception has one table of bounded degree representing the required
power at all of the original jets. Calculations take place over the naturals
by replacing minus one with p−1 and then reducing digits modulo p.
-/

@[expose] public section
namespace Erdos699.JetCover.LineReduction
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 1600000

def checkAt (p : ℕ) (S : Sites) (E : Evaluation) : Bool :=
  S.all fun u => passes p E u.1 u.2.1 u.2.2

private theorem checkAt_sound {p : ℕ} [Fact p.Prime] (S : Sites)
    (F : NatPlane) {E : Evaluation} (he : ∀ u v a b, E u v a b = eval ![2^u+a,2^v+b] F)
    (h : checkAt p S E = true) (i : Fin S.length) :
    modulo p F ∈ pointIdeal (fun j => (coords S i j : ZMod p)) ^ orders S i := by
  apply passes_sound _ _ he
  exact List.all_eq_true.mp h S[i] (List.getElem_mem _)

theorem table_sound {p : ℕ} [Fact p.Prime] {S : Sites} {m : Table}
    (h : checkAt p S (horner m) = true) (i : Fin S.length) :
    polyTable p m ∈ pointIdeal (fun j => (coords S i j : ZMod p)) ^ orders S i := by
  rw [← modulo_table]
  exact checkAt_sound _ _ (horner_eq m) h i

noncomputable def cutNat (p s : ℕ) : NatPlane :=
  if s < 8 then X 1 + C (p-1) * C (s%8) else
    X 0 + C (p-1) * ((if s < 16 then X 1 else 0) + C (s%8))

def cutValue (p x y s : ℕ) : ℕ :=
  if s < 8 then y + (p-1) * (s%8) else
    x + (p-1) * ((if s < 16 then y else 0) + s%8)

private theorem cutEval (p x y s : ℕ) :
    cutValue p x y s = eval ![x,y] (cutNat p s) := by
  unfold cutValue cutNat
  split_ifs <;> simp

private theorem negCast (p : ℕ) [Fact p.Prime] : ((p-1 : ℕ) : ZMod p) = -1 := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]

private theorem modNeg (p : ℕ) [Fact p.Prime] : modulo p (C (p-1)) = -1 := by
  rw [modulo, map_C]
  change C ((p-1 : ℕ) : ZMod p) = (-1 : Plane (ZMod p))
  rw [negCast, map_neg, map_one]

private theorem cutMod (p s : ℕ) [Fact p.Prime] :
    modulo p (cutNat p s) = (cut p s).eqn := by
  unfold cutNat cut
  split_ifs <;> simp only [map_add, map_mul, modNeg] <;>
    simp [modulo, Line.eqn, graphLine, sub_eq_add_neg]

noncomputable def witnessNat (p : ℕ) (ls : List ℕ) (i q : ℕ) (m : Table) : NatPlane :=
  ((ls.take i).map (cutNat p)).prod * (if ls.getD i 0 < 8 then X 0 else X 1)^q +
  C (p-1) * tableNat m

def witnessEval (p : ℕ) (ls : List ℕ) (i q : ℕ) (m : Table) (u v a b : ℕ) : ℕ :=
  let x := 2^u+a
  let y := 2^v+b
  ((ls.take i).map (cutValue p x y)).prod * (if ls.getD i 0 < 8 then x else y)^q +
    (p-1) * horner m u v a b

private theorem witness_eq (p : ℕ) (ls : List ℕ) (i q : ℕ) (m : Table) (u v a b : ℕ) :
    witnessEval p ls i q m u v a b = eval ![2^u+a,2^v+b] (witnessNat p ls i q m) := by
  simp only [witnessEval, witnessNat, horner_eq, map_add, map_mul, map_pow, eval_C,
    map_list_prod, List.map_map, Function.comp_def, ← cutEval]
  split <;> simp

private theorem witness_mod (p : ℕ) [Fact p.Prime] (ls : List ℕ) (i q : ℕ) (m : Table) :
    modulo p (witnessNat p ls i q m) = expr p ls i q - polyTable p m := by
  have h₁ := modNeg p
  have h₂ : modulo p (if ls.getD i 0 < 8 then X 0 else X 1) =
      X (cut p (ls.getD i 0)).k := by
    unfold cut
    split <;> simp [modulo]
  simp only [expr, witnessNat, map_add, map_mul, map_pow, h₁, h₂, modulo_table,
    map_list_prod, List.map_map, Function.comp_def, cutMod, neg_one_mul, sub_eq_add_neg]

def checkWitness (p d : ℕ) (S : Sites) (ls : List ℕ) (i q : ℕ) (m : Table) : Bool :=
  fits d m && checkAt p S (witnessEval p ls i q m)

theorem witness_sound {p d : ℕ} [Fact p.Prime] {S : Sites} {ls : List ℕ} {i q : ℕ}
    (m : Table) (h : checkWitness p d S ls i q m = true) :
    expr p ls i q ∈ represented (fun i j => (coords S i j : ZMod p)) (orders S) d := by
  obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨polyTable p m, fits_sound hd, fun t => ?_⟩
  rw [← witness_mod]
  exact checkAt_sound _ _ (witness_eq p ls i q m) he t

end Erdos699.JetCover.LineReduction
