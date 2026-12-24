module

public import Erdos699.SevenJetSkew

/-!
# Evaluation of dense coefficient tables

A table stores the coefficient of X^i Y^j at position j of row i.
Horner evaluation uses the powers implicitly, while the interpolation
lemmas use the same coefficients as a list of monomials.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Pack

def terms (L : List (List ℕ)) : List Term :=
  L.zipIdx.flatMap fun row => row.1.zipIdx.map fun u => ⟨row.2, u.2, u.1⟩

def horner (L : List (List ℕ)) (a b : ℕ) : ℕ :=
  L.foldr (fun row u => a*u + row.foldr (fun c v => b*v + c) 0) 0

private theorem eval_append (U V : List Term) (a b : ℕ) :
    eval (U ++ V) a b = eval U a b + eval V a b := by
  simp only [eval,List.map_append,List.sum_append]

private theorem eval_row (row : List ℕ) (a b i j : ℕ) :
    eval ((row.zipIdx j).map fun u => ⟨i,u.2,u.1⟩) (a+8) (b+8) =
      a^i * b^j * row.foldr (fun c v => b*v + c) 0 := by
  induction row generalizing j with
  | nil => simp [eval]
  | cons c row ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.foldr_cons]
    simp only [eval,List.map_cons,List.sum_cons,Nat.add_sub_cancel] at ih ⊢
    rw [ih,pow_succ]
    ring

private theorem eval_rows (L : List (List ℕ)) (a b i : ℕ) :
    eval ((L.zipIdx i).flatMap fun row => row.1.zipIdx.map fun u =>
      ⟨row.2,u.2,u.1⟩) (a+8) (b+8) = a^i * horner L a b := by
  induction L generalizing i with
  | nil => simp [eval,horner]
  | cons row L ih =>
    rw [List.zipIdx_cons,List.flatMap_cons,eval_append,eval_row,ih]
    simp only [horner,List.foldr_cons,pow_succ,pow_zero]
    ring

theorem horner_eval (L : List (List ℕ)) (a b : ℕ) :
    horner L a b = Jet.eval (terms L) (a+8) (b+8) := by
  simpa only [terms,pow_zero,one_mul] using (eval_rows L a b 0).symm

end Erdos699.Seven.Jet.Pack
